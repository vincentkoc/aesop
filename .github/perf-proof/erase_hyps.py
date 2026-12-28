"""Profile a single exact-head guard. Run only on the task-owned fork branch."""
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


TARGET = Path("Aesop/Tree/Data/ForwardRuleMatches.lean")
ORIGINAL = """    ForwardRuleMatches where
  normMatches   := go ms.normMatches
  safeMatches   := go ms.safeMatches
  unsafeMatches := go ms.unsafeMatches
where"""
PROFILE = """    ForwardRuleMatches := Id.run do
  let n := ms.normMatches.fold (init := (0 : Nat)) (fun n _ => n + 1)
    + ms.safeMatches.fold (init := (0 : Nat)) (fun n _ => n + 1)
    + ms.unsafeMatches.fold (init := (0 : Nat)) (fun n _ => n + 1)
  dbg_trace s!"AESOP_ERASURE {hs.size} {n}"
  return {
    normMatches   := go ms.normMatches
    safeMatches   := go ms.safeMatches
    unsafeMatches := go ms.unsafeMatches
  }
where"""
CANDIDATE = """    ForwardRuleMatches :=
  if hs.isEmpty then
    ms
  else
    { normMatches := go ms.normMatches
      safeMatches := go ms.safeMatches
      unsafeMatches := go ms.unsafeMatches }
where"""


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
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 4000000",
        "structure ErasureLowerBound (n m : Nat) : Prop where",
        "  le : n ≤ m",
    ]
    for offset in range(1, count + 1):
        lines.extend([
            f"@[aesop safe {offset} forward]",
            f"theorem erasureLiftedBound{offset} (h : ErasureLowerBound n m) : n ≤ m + {offset} := by",
            "  exact Nat.le_trans h.le (Nat.le_add_right _ _)",
        ])
    lines.extend([
        f"example (h : ErasureLowerBound n m) : n ≤ m + {count} := by",
        "  aesop (config := { enableSimp := false, terminal := true, "
        "maxRuleApplications := 1000, maxRuleApplicationDepth := 256 })",
    ])
    return "\n".join(lines) + "\n"


def stats_ms(values):
    return {
        "median": round(statistics.median(values), 3),
        "min": round(min(values), 3),
        "max": round(max(values), 3),
    }


def profile(workloads, env):
    result = {}
    for name, path in workloads.items():
        execution = run(["lean", "-j1", str(path)], timeout=120, env=env)
        events = re.findall(rb"(?m)^AESOP_ERASURE (\d+) (\d+)$",
                            execution.stdout + b"\n" + execution.stderr)
        assert events, f"{name} emitted no erasure events"
        empty_visits = [int(count) for removed, count in events if int(removed) == 0]
        result[name] = {
            "fixture": name,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "empty_removal_calls": len(empty_visits),
            "nonempty_removal_calls": len(events) - len(empty_visits),
            "pending_matches_visited_with_no_removals": sum(empty_visits),
            "peak_pending_matches_with_no_removals": max(empty_visits, default=0),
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
                "named_forward_successes": sum(
                    ok for _, entries in steps for rule, ok in entries if "erasureLiftedBound" in rule
                ),
            }
            if name.startswith("ManyForward"):
                count = int(name.removeprefix("ManyForward"))
                assert rules[mode]["closed_calls"] == 1
                assert rules[mode]["named_forward_successes"] == count, rules[mode]
            if pair:
                measured[mode].append((wall, cpu, sum(row["total"] for row in rows) / 1e6))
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
    for index, metric in enumerate(("wall_ms", "cpu_ms", "tactic_ms")):
        summary[metric] = {mode: stats_ms([trial[index] for trial in times])
                           for mode, times in measured.items()}
        summary[f"paired_before_minus_after_{metric}"] = stats_ms([
            before[index] - after[index] for before, after in zip(measured["before"], measured["after"])
        ])
    emit(summary)


def main(scratch):
    original = TARGET.read_text()
    assert original.count(ORIGINAL) == 1, "the pinned source changed"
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
    workloads = {name: Path(f"AesopTest/{name}.lean") for name in ("Forward", "List")}
    for count in (32, 80):
        name = f"ManyForward{count}"
        fixture = scratch / f"{name}.lean"
        fixture.write_text(workload(count))
        workloads[name] = fixture

    try:
        TARGET.write_text(original.replace(ORIGINAL, PROFILE, 1))
        run(["lake", "--no-cache", "build", "--wfail"], timeout=480)
        evidence = profile(workloads, after_env)
        large = evidence["ManyForward80"]
        if (large["pending_matches_visited_with_no_removals"] < 1000 or
                large["peak_pending_matches_with_no_removals"] < 20 or
                not any(evidence[name]["pending_matches_visited_with_no_removals"]
                        for name in ("Forward", "List"))):
            emit({"disposition": "insufficient work on this path; candidate not built"})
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


with tempfile.TemporaryDirectory(prefix="aesop-erase-hyps-", dir=os.environ["RUNNER_TEMP"]) as tmp:
    main(Path(tmp))
