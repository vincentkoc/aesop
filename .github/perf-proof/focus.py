"""Profile and compare interval-based focus computation on actual Aesop scripts."""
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


TARGET = Path("Aesop/Script/UScriptToSScript.lean")
ORIGINAL = """partial def focusableGoals (t : StepTree) : Std.HashMap MVarId Nat :=
  runST (λ _ => go t |>.run ∅) |>.2
where
  go {σ} : StepTree → StateRefT (Std.HashMap MVarId Nat) (ST σ) (Array Nat)
    | .empty => return #[]
    | .node step i children => do
      let childIndexes := sortDedupArrays $ ← children.mapM go
      let indexes :=
        (Array.mkEmpty $ childIndexes.size + 1).push i ++ childIndexes
      if isConsecutiveSequence indexes then
        let lastIndex := childIndexes[childIndexes.size - 1]?.getD i
        modify (·.insert step.preGoal lastIndex)
      return indexes"""
CANDIDATE = """partial def focusableGoals (t : StepTree) : Std.HashMap MVarId Nat :=
  runST (λ _ => go t |>.run ∅) |>.2
where
  coalesce (ranges : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
    let mut packed := #[]
    for next in ranges.qsort (fun a b => a.1 < b.1) do
      if let some previous := packed.back? then
        if next.1 ≤ previous.2 + 1 then
          packed := packed.set! (packed.size - 1) (previous.1, max previous.2 next.2)
          continue
      packed := packed.push next
    return packed

  go {σ} : StepTree → StateRefT (Std.HashMap MVarId Nat) (ST σ) (Array (Nat × Nat))
    | .empty => return #[]
    | .node step i children => do
      let childRanges ← children.foldlM (init := #[]) fun ranges child => do
        return ranges ++ (← go child)
      let ranges := coalesce (childRanges.push (i, i))
      -- A focusable subtree forms one interval and starts with its own step.
      if ranges.size == 1 && childRanges.all (i < ·.1) then
        modify (·.insert step.preGoal ranges[0]!.2)
      return ranges"""
PROFILE_POINT = """  let focusable := stepTree.focusableGoals"""
PROFILE = '''  let started ← IO.monoNanosNow
  let heartbeats ← IO.getNumHeartbeats
  let focusableRef ← IO.mkRef stepTree.focusableGoals
  let usedHeartbeats := (← IO.getNumHeartbeats) - heartbeats
  let elapsed := (← IO.monoNanosNow) - started
  let focusable ← focusableRef.get
  dbg_trace s!"AESOP_SCRIPT_FOCUS {elapsed} {usedHeartbeats} {uscript.size} {focusable.size}"\n'''


def run(command, **kwargs):
    result = subprocess.run(command, capture_output=True, **kwargs)
    if result.returncode:
        print((result.stdout + result.stderr).decode(errors="replace")[-4000:], flush=True)
        result.check_returncode()
    return result


def emit(summary):
    print(json.dumps(summary, sort_keys=True), flush=True)


def workload(count, balanced, allocation_probe=False):
    levels = [f"(n + {i} = n + {i})" for i in range(count)]
    if balanced:
        while len(levels) > 1:
            levels = [f"({a} ∧ {b})" for a, b in zip(levels[::2], levels[1::2])]
        expr = levels[0]
    else:
        expr = " ∧ ".join(levels)
    lines = [
        "import Aesop",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 4000000",
        "set_option aesop.check.script true",
    ]
    tactic = "aesop? (config := { enableSimp := false, maxRuleApplications := 4000, maxRuleApplicationDepth := 512 })"
    if allocation_probe:
        lines.extend([
            "open Lean Elab Tactic",
            'elab "measure_script" : tactic => do',
            "  let start ← IO.getNumHeartbeats",
            "  evalTactic (← `(tactic| " + tactic + "))",
            "  let finish ← IO.getNumHeartbeats",
            '  logInfo m!"AESOP_FOCUS_HEARTBEATS {finish - start}"',
        ])
        tactic = "measure_script"
    lines.extend([f"example (n : Nat) : {expr} := by", "  " + tactic])
    return "\n".join(lines) + "\n"


def allocation_compare(envs):
    source = workload(128, balanced=True, allocation_probe=True)
    outputs = set()
    values = {name: [] for name in envs}
    for pair in range(3):
        order = list(envs) if pair % 2 == 0 else list(reversed(envs))
        for mode in order:
            execution = run(["lean", "-j1", "--stdin"], input=source.encode(),
                            timeout=120, env=envs[mode])
            output = execution.stdout + b"\0" + execution.stderr
            counts = re.findall(rb"AESOP_FOCUS_HEARTBEATS (\d+)", output)
            assert len(counts) == 1 and int(counts[0]) > 0, mode
            values[mode].append(int(counts[0]))
            outputs.add(hashlib.sha256(re.sub(rb"AESOP_FOCUS_HEARTBEATS \d+",
                                             b"AESOP_FOCUS_HEARTBEATS <count>", output)).hexdigest())
    assert len(outputs) == 1, "allocation probe changed diagnostics"
    emit({"fixture": "BalancedScript128", "metric": "tactic small allocations", "pairs": 3,
          "errors": 0, "identical_normalized_diagnostics": True,
          "measures": {name: stats_ms(counts) for name, counts in values.items()}})


def stats_ms(values):
    return {
        "median": round(statistics.median(values), 3),
        "min": round(min(values), 3),
        "max": round(max(values), 3),
    }


def profile(workloads, env, scratch):
    result = {}
    record = scratch / "profile-stats.jsonl"
    for name, path in workloads.items():
        record.unlink(missing_ok=True)
        execution = run(["lean", "-j1", f"-Daesop.stats.file={record}", str(path)],
                        timeout=120, env=env)
        events = re.findall(rb"(?m)^AESOP_SCRIPT_FOCUS (\d+) (\d+) (\d+) (\d+)$",
                            execution.stdout + b"\n" + execution.stderr)
        assert events, f"{name} emitted no focus events"
        leaf_ns, allocations, steps, goals = map(sum, zip(*(map(int, event) for event in events)))
        rows = [json.loads(line) for line in record.read_text().splitlines()]
        script = sum(row["script"] for row in rows)
        tactic = sum(row["total"] for row in rows)
        assert script > 0 and tactic > 0, name
        result[name] = {
            "fixture": name,
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "focus_calls": len(events),
            "script_steps": steps,
            "focusable_goals": goals,
            "leaf_small_allocations": allocations,
            "leaf_ms": round(leaf_ns / 1e6, 3),
            "script_ms": round(script / 1e6, 3),
            "tactic_ms": round(tactic / 1e6, 3),
            "leaf_script_share": round(leaf_ns / script, 4),
            "leaf_tactic_share": round(leaf_ns / tactic, 4),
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
            }
            if name.endswith("128"):
                assert rules[mode]["closed_calls"] == 1
                assert b"Try this:" in execution.stdout + execution.stderr, name
            if pair:
                measured[mode].append((
                    wall, cpu,
                    sum(row["total"] for row in rows) / 1e6,
                    sum(row["script"] for row in rows) / 1e6,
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
    for index, metric in enumerate(("wall_ms", "cpu_ms", "tactic_ms", "script_ms")):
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
    workloads = {name: Path(f"AesopTest/{name}.lean") for name in ("Tauto", "List")}
    for shape, balanced in (("Balanced", True), ("RightNested", False)):
        name = f"{shape}Script128"
        fixture = scratch / f"{name}.lean"
        fixture.write_text(workload(128, balanced))
        workloads[name] = fixture

    try:
        TARGET.write_text(original.replace(PROFILE_POINT, PROFILE, 1))
        run(["lake", "--no-cache", "build", "--wfail"], timeout=480)
        evidence = profile(workloads, after_env, scratch)
        typical = (evidence[name] for name in ("Tauto", "List", "BalancedScript128"))
        if not any(sample["leaf_ms"] >= 0.5 and sample["leaf_script_share"] >= 0.1
                   and sample["leaf_tactic_share"] >= 0.01 for sample in typical):
            emit({"disposition": "focus leaf not material on ordinary shapes; candidate not built"})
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
        allocation_compare({"before": before_env, "after": after_env})
        emit({"disposition": "review measured results"})
    finally:
        TARGET.write_text(original)


with tempfile.TemporaryDirectory(prefix="aesop-focus-", dir=os.environ["RUNNER_TEMP"]) as tmp:
    main(Path(tmp))
