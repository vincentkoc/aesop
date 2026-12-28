"""Profile Aesop rule-set construction and check one isolated candidate."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import statistics
import subprocess
import tempfile
import time


TARGET = Path("Aesop/RuleSet.lean")
ORIGINAL = """  for (rs, simpExtName, simprocExtName) in rss do
    result := { result with
      toBaseRuleSet := result.toBaseRuleSet.merge rs.toBaseRuleSet"""
CANDIDATE = """  for h : i in [:rss.size] do
    let (rs, simpExtName, simprocExtName) := rss[i]
    result := { result with
      toBaseRuleSet :=
        if i == 0 then rs.toBaseRuleSet else result.toBaseRuleSet.merge rs.toBaseRuleSet"""
PROFILE_POINT = """  let mut result := ∅
  let simpTheorems ← getSimpTheorems"""
PROFILE = """  let firstNames := match rss[0]? with
    | none => 0
    | some (rs, _, _) => rs.ruleNames.foldl (init := (0 : Nat)) (fun n _ _ => n + 1)
  dbg_trace s!"AESOP_FIRST_SET {rss.size} {firstNames}"
  let mut result := ∅
  let simpTheorems ← getSimpTheorems"""
ISSUE_250 = """import Aesop

example (P : Prop) (hP : ¬ P) : False := by
  set_option trace.aesop true in
  aesop
"""


def run(command, **kwargs):
    result = subprocess.run(command, capture_output=True, **kwargs)
    if result.returncode:
        print((result.stdout + result.stderr).decode(errors="replace")[-4000:], flush=True)
        result.check_returncode()
    return result


def emit(summary):
    print(json.dumps(summary, sort_keys=True), flush=True)


def workload(count):
    lines = [
        "import Aesop",
        "structure BatchFact (index : Nat) : Prop where",
        "  witness : True",
    ]
    for index in range(count):
        lines.extend([
            "@[aesop safe apply]",
            f"theorem batchRule{index} : BatchFact {index} := ⟨True.intro⟩",
        ])
    for trial in range(64):
        index = trial * 37 % count
        lines.extend([
            f"example : BatchFact {index} := by",
            "  aesop (rule_sets := [-builtin]) (config := { terminal := true })",
        ])
    return "\n".join(lines) + "\n"


def issue250(scratch, env):
    source = scratch / "Issue250.lean"
    source.write_text(ISSUE_250)
    execution = subprocess.run(
        ["lean", "-j1", str(source)],
        capture_output=True, env=env, timeout=90,
    )
    output = (execution.stdout + execution.stderr).decode(errors="replace")
    emit({
        "issue": 250,
        "exit_code": execution.returncode,
        "unsolved_goals": "unsolved goals" in output,
        "heartbeat_timeout": "maximum number of heartbeats" in output,
        "application_depth_limit": "maximum rule application depth" in output,
        "apply_hyps_step_entries": len(re.findall(r"(?m)^\s*\[aesop\][^\n]*applyHyps", output)),
        "target_false": bool(re.search(r"⊢\s*False\b", output)),
        "target_p": bool(re.search(r"⊢\s*P\b", output)),
        "trace_lines": [line.strip() for line in output.splitlines()
                        if "applyHyps" in line or "⊢ P" in line or "⊢ False" in line][:12],
        "first_errors": [line.strip() for line in output.splitlines() if "error:" in line][:3],
    })


def stats_ms(values):
    return {
        "median": round(statistics.median(values), 3),
        "min": round(min(values), 3),
        "max": round(max(values), 3),
    }


def profile(workloads, env, timing_env, scratch):
    result = {}
    record = scratch / "profile-stats.jsonl"
    for name, path in workloads.items():
        execution = run(["lean", "-j1", str(path)], timeout=120, env=env)
        events = re.findall(rb"(?m)^AESOP_FIRST_SET (\d+) (\d+)$",
                            execution.stdout + b"\n" + execution.stderr)
        assert events, f"{name} emitted no construction events"
        counts = [int(count) for _, count in events]
        record.unlink(missing_ok=True)
        run(["lean", "-j1", f"-Daesop.stats.file={record}", str(path)], timeout=120, env=timing_env)
        rows = [json.loads(line) for line in record.read_text().splitlines()]
        assert rows, name
        total = sum(row["total"] for row in rows)
        construction = sum(row["ruleSetConstruction"] for row in rows)
        result[name] = {
            "fixture": name,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "tactic_calls": len(rows),
            "construction_calls": len(events),
            "first_rule_name_entries_rebuilt": sum(counts),
            "peak_first_rule_name_entries": max(counts),
            "one_set_constructions": sum(int(sets) == 1 for sets, _ in events),
            "tactic_ms": round(total / 1e6, 3),
            "construction_ms": round(construction / 1e6, 3),
            "construction_share": round(construction / total, 4),
            "errors": 0,
        }
        emit(result[name])
    return result


def compare(name, path, envs, record):
    measured = {mode: [] for mode in envs}
    outputs = set()
    rule_fingerprints = set()
    rules = {}
    for pair in range(13):  # One warmup per variant, then 12 measured pairs.
        order = list(envs) if pair % 2 else list(reversed(envs))
        for mode in order:
            record.unlink(missing_ok=True)
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = time.perf_counter_ns()
            execution = run(["lean", "-j1", f"-Daesop.stats.file={record}", str(path)],
                            timeout=120, env=envs[mode])
            wall = (time.perf_counter_ns() - start) / 1e6
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu = 1000 * (after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime)
            rows = [json.loads(line) for line in record.read_text().splitlines()]
            assert rows, f"{name}/{mode}: no Aesop calls"
            outputs.add(hashlib.sha256(execution.stdout + b"\0" + execution.stderr).hexdigest())
            steps = [
                (row["goalSolved"], [(r["rule"]["rendered"], r["successful"]) for r in row["ruleStats"]])
                for row in rows
            ]
            fingerprint = hashlib.sha256(json.dumps(steps).encode()).hexdigest()
            rule_fingerprints.add(fingerprint)
            rules[mode] = {
                "tactic_calls": len(rows),
                "closed_calls": sum(row["goalSolved"] for row in rows),
                "successful_rules": sum(ok for _, entries in steps for _, ok in entries),
                "named_rule_successes": sum(
                    ok for _, entries in steps for rule, ok in entries if "batchRule" in rule
                ),
            }
            if name.startswith("RuleSet"):
                assert rules[mode]["closed_calls"] == 64
                assert rules[mode]["named_rule_successes"] == 64, rules[mode]
            if pair:
                measured[mode].append((
                    wall, cpu,
                    sum(row["total"] for row in rows) / 1e6,
                    sum(row["ruleSetConstruction"] for row in rows) / 1e6,
                ))
    assert len(outputs) == len(rule_fingerprints) == 1, f"{name} changed tactic output or rule order"
    summary = {
        "fixture": name,
        "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "pairs": 12,
        "errors": 0,
        "rule_fingerprint": rule_fingerprints.pop(),
        "identical_diagnostics": True,
        **rules["before"],
    }
    for index, metric in enumerate(("wall_ms", "cpu_ms", "tactic_ms", "construction_ms")):
        summary[metric] = {mode: stats_ms([trial[index] for trial in times])
                           for mode, times in measured.items()}
        summary[f"paired_before_minus_after_{metric}"] = stats_ms([
            before[index] - after[index] for before, after in zip(measured["before"], measured["after"])
        ])
    emit(summary)


def main(scratch):
    original = TARGET.read_text()
    assert original.count(ORIGINAL) == original.count(PROFILE_POINT) == 1, "the pinned source changed"
    incoming = run(["lake", "env", "printenv", "LEAN_PATH"], timeout=30).stdout.decode().strip()
    build_lib = (Path.cwd() / ".lake/build/lib/lean").resolve()
    paths = incoming.split(os.pathsep)
    assert paths.count(str(build_lib)) == 1, "could not isolate the baseline Aesop libraries"
    baseline_lib = scratch / "baseline-lib"
    shutil.copytree(build_lib, baseline_lib)
    before_env = {**os.environ, "LEAN_PATH": os.pathsep.join(
        str(baseline_lib) if part == str(build_lib) else part for part in paths
    )}
    after_env = {**os.environ, "LEAN_PATH": incoming}
    workloads = {name: Path(f"AesopTest/{name}.lean") for name in ("LocalRuleSet", "List")}
    for count in (64, 512):
        name = f"RuleSet{count}"
        fixture = scratch / f"{name}.lean"
        fixture.write_text(workload(count))
        workloads[name] = fixture

    try:
        issue250(scratch, before_env)
        TARGET.write_text(original.replace(PROFILE_POINT, PROFILE, 1))
        run(["lake", "--no-cache", "build", "--wfail"], timeout=480)
        generated = {name: path for name, path in workloads.items() if name.startswith("RuleSet")}
        evidence = profile(generated, after_env, before_env, scratch)
        large = evidence["RuleSet512"]
        if (large["first_rule_name_entries_rebuilt"] < 512 * 64 or
                large["one_set_constructions"] != 64 or
                large["construction_share"] < 0.1):
            emit({"disposition": "insufficient rule-set setup work; candidate not built"})
            return

        TARGET.write_text(original.replace(ORIGINAL, CANDIDATE, 1))
        run(["lake", "--no-cache", "build", "--wfail"], timeout=480)
        emit({"candidate_strict_build": "passed",
              "candidate_source_sha256": hashlib.sha256(TARGET.read_bytes()).hexdigest()})
        output = run(["lake", "test"], timeout=600)
        tail = output.stdout.decode(errors="replace").splitlines()
        if tail:
            print(tail[-1], flush=True)
        emit({"candidate_native_tests": "passed"})
        for name, path in workloads.items():
            compare(name, path, {"before": before_env, "after": after_env}, scratch / "stats.jsonl")
        emit({"disposition": "review measured results"})
    finally:
        TARGET.write_text(original)


with tempfile.TemporaryDirectory(prefix="aesop-rules-", dir=os.environ["RUNNER_TEMP"]) as tmp:
    main(Path(tmp))
