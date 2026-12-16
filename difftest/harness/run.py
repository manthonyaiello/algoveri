"""Submit, resume, compare and render differential-testing evidence through grid."""

import argparse
import base64
from concurrent.futures import ThreadPoolExecutor, as_completed
import io
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tarfile
import time

from .worker import ROOT, adapter, digest, execute, verify_ids
from difftest.lean_baseline.check import COMPATIBILITY_PROBLEMS, PRELUDE


TOOLS = {"lean": "lean@1", "spark": "fsf@1", "control": "fsf@1", "tests": "lean@1"}


def command(argv):
    """Capture one local orchestration command without a shell."""
    return subprocess.run(argv, cwd=ROOT, capture_output=True, text=True)


def provenance():
    """Require a clean tracked and untracked worktree before submission."""
    sha = command(["git", "rev-parse", "HEAD"])
    status = command(["git", "status", "--porcelain", "--untracked-files=all"])
    if sha.returncode or status.returncode or status.stdout:
        raise RuntimeError("a clean committed worktree is required")
    return {"head_sha": sha.stdout.strip(), "clean_worktree": True}


def sources(problem, arm):
    """Fingerprint inputs that can affect an arm without invalidating reporting-only edits."""
    paths = [ROOT / "difftest/harness/worker.py", ROOT / "difftest/problems" / problem / "generator.py"]
    for extra in getattr(adapter(problem, ROOT), "EXTRA_SOURCES", ()):
        path = Path(extra)
        if path.is_absolute() or ".." in path.parts or not path.parts or path.parts[0] != "difftest":
            raise ValueError("extra source must be a difftest-relative path")
        paths.append(ROOT / path)
    if arm == "lean":
        paths += [ROOT / "difftest/lean_baseline/check.py",
                  ROOT / "difftest/harness/axiom_audit.lean",
                  ROOT / "difftest/harness/protocol.lean",
                  ROOT / "difftest/harness/exception_check.lean",
                  ROOT / "difftest/problems" / problem / "restatement.lean",
                  ROOT / "algoveri_data" / problem / "lean_spec.lean"]
        if problem in COMPATIBILITY_PROBLEMS:
            paths.append(ROOT / PRELUDE)
    elif arm in {"spark", "control"}:
        paths += [ROOT / "difftest/harness/judge_io.ada",
                  ROOT / "difftest/harness/exception_check.ada",
                  ROOT / "difftest/problems" / problem / "spark_judge.ada",
                  ROOT / "algoveri_data" / problem / "spark_spec.ada"]
    else:
        paths += [ROOT / "difftest/lean_baseline/check.py", ROOT / PRELUDE,
                  ROOT / "difftest/harness/run.py", ROOT / "difftest/harness/axiom_audit.lean",
                  *sorted((ROOT / "difftest/harness").glob("test_*.py")),
                  *sorted((ROOT / "difftest/harness/fixtures").glob("*.ada"))]
        paths += [path for name in ("manifest.py", "certificate_units.py")
                  if (path := ROOT / "difftest/harness" / name).is_file()]
    return {str(path.relative_to(ROOT)): digest(path.read_bytes()) for path in paths}


def ada_code(data):
    """Ignore blank lines and full-line Ada documentation when comparing source inputs."""
    return b"\n".join(line for line in data.splitlines()
                       if line.strip() and not line.lstrip().startswith(b"--"))


def sources_match(attempt, problem):
    """Reject stale executable inputs while retaining results across Ada comment edits."""
    current = sources(problem, attempt["arm"])
    recorded = attempt.get("sources")
    if recorded is None:
        return attempt["smoke"]
    if set(recorded) != set(current):
        return False
    for path, source_hash in recorded.items():
        if source_hash == current[path]:
            continue
        if not path.endswith(".ada"):
            return False
        old = command(["git", "show", attempt["submission"]["head_sha"] + ":" + path])
        if old.returncode or digest(old.stdout.encode()) != source_hash:
            return False
        if ada_code(old.stdout.encode()) != ada_code((ROOT / path).read_bytes()):
            return False
    return True


def save(path, state):
    """Atomically preserve job IDs and completed evidence."""
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def cost(record, step, seconds, size, tick=157):
    """Write measured steps over ten seconds through the cost ledger command."""
    if seconds is None or seconds < 10 or record.get("cost_logged"):
        return
    ledger_step = f"tick-{tick}:gate"
    result = command(["cost-row", "-r", "algoveri", ledger_step, size + "; " + step, str(seconds)])
    if result.returncode:
        raise RuntimeError("cost-row failed: " + result.stderr.strip())
    record["cost_logged"] = True
    record["cost_step"] = ledger_step


def library_payload(path):
    """Carry public SPARKlib sources in the action without committing a dependency copy."""
    if not path or not (path / "src").is_dir():
        raise ValueError("--sparklib must name the Alire SPARKlib 16.1.0 release")
    metadata = (path / "alire.toml").read_text()
    if not re.search(r'version\s*=\s*"16\.1\.0"', metadata):
        raise ValueError("expected SPARKlib 16.1.0")
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w:gz") as archive:
        archive.add(path / "src", arcname="sparklib/src")
        for name in ("sparklib.gpr", "sparklib_common.gpr"):
            archive.add(path / name, arcname="sparklib/" + name)
    return base64.b64encode(buffer.getvalue()).decode()


def submit(args, arm, shard, smoke, payload, case_ids=None, no_cache=False):
    """Submit an unpinned detached action, reserving exactly one CPU."""
    argv = ["python3", "-m", "difftest.harness.run", "worker", "--problem", args.problem,
            "--arm", arm, "--shard", str(shard), "--seed", str(args.seed),
            "--process-timeout", str(max(1, args.action_deadline - 20))]
    if smoke:
        argv.append("--smoke")
    for case_id in case_ids or []:
        argv.extend(["--case-id", case_id])
    if arm in {"spark", "control"}:
        argv = ["sh", "-c", 'set -eu; printf %s "$@" | base64 -d | tar -xz; '
                'exec ' + shlex.join(argv),
                "payload", *[payload[i:i + 60000] for i in range(0, len(payload), 60000)]]
    grid_args = ["grid", "job", "run", "--tools", TOOLS[arm], "--up-to", "1",
                 "--timeout", str(args.action_deadline), "--detach"]
    if no_cache:
        grid_args.append("--no-cache")
    result = command([*grid_args, "--", *argv])
    match = re.search(r"^job-[a-f0-9-]+$", result.stdout, re.MULTILINE)
    if result.returncode or not match:
        raise RuntimeError("submission failed; prior jobs retained: " + result.stderr.strip())
    return match.group()


def collect(job):
    """Collect one job with its actual manifest provenance and environment resolution."""
    result = command(["grid", "job", "collect", job])
    manifest_path = ROOT / ".grid/jobs" / job / "manifest.json"
    if not manifest_path.exists():
        return {"status": "uncollected", "cause": result.stderr}
    record = json.loads(manifest_path.read_text())
    timestamps = record.get("timestamps", {})
    start, end = timestamps.get("execution_start"), timestamps.get("execution_completed")
    elapsed = round(end["seconds"] - start["seconds"]
                    + (end["nanos"] - start["nanos"]) / 1e9, 3) if start and end else None
    portable = {"head_sha": record["sha"], "clean_worktree": not record["dirty"],
                "environment": record["environment"], "revision": record["environment_revision"],
                "action_wall_seconds": elapsed, "cached_result": record.get("cached_result"),
                "action_deadline_seconds": record["timeout"],
                "reapi_status_code": record.get("status_code"),
                "exit_code": record.get("exit_code")}
    if not record.get("collected"):
        lost = result.returncode == 125 and "operation is gone" in result.stderr
        portable.update(status="operation_lost" if lost else "uncollected", cause=result.stderr)
        if lost:
            portable["collection_exit_code"] = result.returncode
    elif result.returncode or record.get("exit_code") or record.get("status_code"):
        portable.update(status="action_error", stdout=result.stdout, stderr=result.stderr)
    else:
        try:
            portable.update(json.loads(result.stdout))
        except ValueError:
            portable.update(status="protocol_error", stdout=result.stdout, stderr=result.stderr)
    return portable


def merged_records(attempts):
    """Merge case retries without replacing successful decisions from earlier attempts."""
    records = {}
    for attempt in attempts:
        if attempt.get("full_population") and attempt.get("result", {}).get("verdicts"):
            records = {}
        for record in attempt.get("result", {}).get("verdicts", []):
            previous = records.get(record["id"])
            if previous and not previous.get("error") and previous != record:
                raise ValueError("retry tried to replace a successful case: " + record["id"])
            records[record["id"]] = record
    return list(records.values())


def retry_cases(attempts, status):
    """Retry only unfinished cases after process death, preserving finished case errors too."""
    records = merged_records(attempts)
    if status == "process_incomplete":
        return [record["id"] for record in records if record.get("unfinished")]
    if status == "case_errors":
        return [record["id"] for record in records if record.get("error")]
    return None


def run(args):
    """Submit independent items together, then checkpoint each collection separately."""
    started = time.monotonic()
    state = json.loads(args.state.read_text()) if args.state.exists() else {
        "schema": 1, "problem": args.problem, "seed": args.seed, "jobs": {}, "steps": []}
    state.setdefault("tick", getattr(args, "tick", 157))
    if (state["problem"], state["seed"]) != (args.problem, args.seed):
        raise ValueError("checkpoint problem or seed differs")
    head = provenance()
    if args.action_deadline != 300 and (not args.deadline_reason or not args.deadline_reason.read_text().strip()):
        raise ValueError("a nonstandard action deadline requires --deadline-reason with an explanation file")
    for key, attempts in state["jobs"].items():
        for attempt in attempts:
            result = attempt.get("result", {})
            cost(result, key, result.get("action_wall_seconds"), "1 action", state["tick"])
    for step in state["steps"]:
        cost(step, step["phase"], step["wall_seconds"], "1 orchestration", state["tick"])
    save(args.state, state)
    if args.phase == "smoke":
        items = [("lean", 0, True), ("spark", 0, True)]
    else:
        for arm in ("lean", "spark"):
            smoke = state["jobs"].get("smoke-" + arm, [])
            if not smoke or smoke[-1].get("result", {}).get("status") != "pass":
                raise ValueError("both environment smokes must pass before the batch")
        if args.phase == "tests":
            items = [("tests", 0, False)]
        else:
            shards = sorted({case["input_index"] // 16 for case in adapter(args.problem).generate(args.seed)})
            items = [(arm, shard, False) for shard in shards
                     for arm in ("lean", "spark", "control")] + [("tests", 0, False)]
    payload = library_payload(args.sparklib) if any(a in {"spark", "control"} for a, _, _ in items) else None
    keys = []
    submitted = 0
    try:
        for arm, shard, smoke in items:
            key = "smoke-" + arm if smoke else ("tests" if arm == "tests" else f"{arm}-{shard}")
            keys.append(key)
            attempts = state["jobs"].setdefault(key, [])
            retry_ids = None
            lost_retry = False
            full_rerun = args.phase == "batch" and args.rerun_batch and arm != "tests"
            if key in args.retry or (full_rerun and attempts):
                status = attempts[-1].get("result", {}).get("status") if attempts else None
                lost_retry = status == "operation_lost"
                changed = attempts and attempts[-1].get("sources") != sources(args.problem, arm)
                if status in {None, "uncollected"} or (status == "pass" and not changed and not full_rerun and not smoke):
                    raise ValueError("retry requires failure, changed source inputs or a smoke item: " + key)
                if not full_rerun:
                    retry_ids = retry_cases(attempts, status)
            elif attempts:
                if attempts[-1].get("result", {}).get("status") == "pass" and not sources_match(attempts[-1], args.problem):
                    raise ValueError("source inputs changed; explicitly retry " + key)
                continue
            job = submit(args, arm, shard, smoke, payload, retry_ids,
                         no_cache=lost_retry or (smoke and key in args.retry))
            submitted += 1
            attempts.append({"job_id": job, "arm": arm, "shard": shard, "smoke": smoke,
                             "submission": head, "selector": TOOLS[arm],
                             "sources": sources(args.problem, arm), "case_ids": retry_ids,
                             "full_population": retry_ids is None, "driver": "difftest.harness.run",
                             "designed_deadline_seconds": 300, "requested_deadline_seconds": args.action_deadline,
                             "deadline_reason": args.deadline_reason.read_text().strip() if args.deadline_reason else None})
            save(args.state, state)
        pending = [(key, state["jobs"][key][-1]) for key in keys
                   if state["jobs"][key][-1].get("result", {}).get("status") in {None, "uncollected"}]
        with ThreadPoolExecutor(max_workers=8) as pool:
            futures = {pool.submit(collect, attempt["job_id"]): (key, attempt)
                       for key, attempt in pending}
            for future in as_completed(futures):
                key, attempt = futures[future]
                try:
                    result = future.result()
                except Exception as exc:
                    result = {"status": "uncollected", "cause": str(exc)}
                attempt["result"] = result
                save(args.state, state)
                if result.get("head_sha") != attempt["submission"]["head_sha"] or result.get("clean_worktree") is not True:
                    if result["status"] != "uncollected":
                        result.update(status="provenance_error")
                environment, major = attempt["selector"].split("@")
                if environment == "fsf":
                    environment = "spark-fsf"
                if result["status"] in {"pass", "case_errors", "process_incomplete"} and (
                    result.get("environment") != environment
                    or str(result.get("revision")).split(".")[0] != major
                ):
                    result.update(status="environment_error")
                cost(result, key, result.get("action_wall_seconds"), "1 action", state["tick"])
                save(args.state, state)
        statuses = {key: state["jobs"][key][-1].get("result", {}).get("status") for key in keys}
        for key in keys:
            attempt = state["jobs"][key][-1]
            if not attempt["smoke"] and attempt["arm"] in {"lean", "spark", "control"} and statuses[key] == "pass":
                if any(record.get("error") for record in merged_records(state["jobs"][key])):
                    statuses[key] = "case_errors"
        print(json.dumps(statuses, sort_keys=True))
        return int(any(status != "pass" for status in statuses.values()))
    finally:
        step = {"phase": args.phase, **head, "wall_seconds": round(time.monotonic() - started, 3),
                "submitted_actions": submitted}
        state["steps"].append(step)
        save(args.state, state)
        cost(step, args.phase, step["wall_seconds"], f"{submitted} actions; {len(keys)} items", state["tick"])
        save(args.state, state)


def compare(cases, arms):
    """Compare both predicates, listing every disagreement and machine exclusion."""
    for verdicts in arms.values():
        verify_ids(cases, verdicts)
    indexed = {arm: {v["id"]: v for v in records} for arm, records in arms.items()}
    disagreements, controls, bounds, errors = [], [], [], []
    tested_inputs, rejected_inputs = set(), set()
    lean_rejected_inputs, lean_rejected_cases = set(), 0
    for case in cases:
        case_id = case["id"]
        for arm in arms:
            record = indexed[arm][case_id]
            if record.get("error"):
                errors.append({"arm": arm, **record})
        reference = indexed["lean"][case_id]
        if reference.get("error"):
            continue
        expected_pre = case.get("expected_pre", True)
        if type(expected_pre) is not bool or reference["pre"] != expected_pre:
            raise ValueError("generator's precondition oracle disagrees with Lean: " + case_id)
        if reference["pre"]:
            expected_post = case["expected_post"] if "expected_post" in case else case["candidate"] == case["correct"]
            if type(expected_post) is not bool or reference["post"] != expected_post:
                raise ValueError("generator's oracle disagrees with Lean: " + case_id)
        else:
            lean_rejected_inputs.add(case.get("input_index", case_id))
            lean_rejected_cases += 1
        for arm, destination in (("spark", disagreements), ("control", controls)):
            other = indexed[arm][case_id]
            if other.get("error"):
                continue
            if other.get("bounds"):
                if arm == "spark":
                    bounds.append({"id": case_id, "bounds": other["bounds"]})
                continue
            if arm == "spark" and reference["pre"]:
                input_id = case.get("input_index", case_id)
                tested_inputs.add(input_id)
                if other["pre"] is False:
                    rejected_inputs.add(input_id)
            if reference["pre"] != other["pre"]:
                destination.append({"id": case_id, "predicate": "pre", "lean": reference, arm: other})
            elif reference["pre"] and reference["post"] != other["post"]:
                destination.append({"id": case_id, "lean": reference, arm: other})
    caught = any(record["lean"]["pre"] and record["control"]["pre"]
                 and record["lean"]["post"] is False and record["control"]["post"] is True
                 for record in controls)
    targeted = {}
    for case in cases:
        target = case.get("control_target")
        if target is None:
            continue
        if not isinstance(target, str) or not target:
            raise ValueError("control_target must be a nonempty string")
        records = {arm: indexed[arm][case["id"]] for arm in indexed}
        detected = all(records[arm].get("pre") is True for arm in records) and (
            records["lean"].get("post") is False
            and records["spark"].get("post") is False
            and records["control"].get("post") is True)
        targeted.setdefault(target, []).extend([case["id"]] if detected else [])
    return {"disagreements": disagreements, "control_disagreements": controls,
            **({"targeted_controls": targeted} if targeted else {}),
            "machine_bounds": bounds, "control_caught": caught, "case_errors": errors,
            "representable_inputs_tested": len(tested_inputs),
            "representable_inputs_rejected_by_spark_pre": len(rejected_inputs),
            **({"lean_pre_rejected_inputs": len(lean_rejected_inputs),
                "lean_pre_rejected_cases": lean_rejected_cases} if lean_rejected_cases else {})}


def portable(value):
    """Remove worker temporary directory prefixes from historical diagnostics."""
    if isinstance(value, dict):
        return {key: portable(item) for key, item in value.items()}
    if isinstance(value, list):
        return [portable(item) for item in value]
    if isinstance(value, str):
        value = re.sub(r"REAPI status 4:.*timed out after ([0-9.]+) seconds",
                       r"REAPI status 4: action timed out after \1 seconds", value)
        return re.sub(r"/home/[^/\s]+/\.local/share/grid/worker/work/[^/\s]+/tmp/[^/\s]+/", "", value)
    return value


def gate_record(cases, evidence, summary):
    """Require complete clean-head execution, bounded actions, tests and a caught control."""
    latest = {item["item"]: item for item in evidence}
    keys = [f"{arm}-{shard}" for arm in ("lean", "spark", "control")
            for shard in sorted({case["input_index"] // 16 for case in cases})]
    batch = [latest[key]["result"] for key in keys if key in latest]
    heads = sorted({record.get("head_sha", "") for record in batch})
    problems = []
    if not summary["control_caught"]:
        problems.append("seeded control was not caught")
    for target, detections in summary.get("targeted_controls", {}).items():
        if not detections:
            problems.append("seeded certificate control was not caught: " + target)
    if summary["case_errors"]:
        problems.append("population has case errors")
    if len(batch) != len(keys) or len(heads) != 1 or not heads[0]:
        problems.append("full batch did not run at one head")
    head = heads[0] if len(heads) == 1 else None
    total_arms = {arm for record in batch for arm in record.get("total_precondition_arms", [])}
    for key in keys:
        if key.rsplit("-", 1)[0] in total_arms:
            records = merged_records([item for item in evidence if item["item"] == key])
            rejected = [record["id"] for record in records if record.get("pre") is False]
            if rejected:
                problems.append("declared total precondition rejected batch cases in " + key + ": " + ", ".join(rejected))
    attempt_deadlines = []
    for item in evidence:
        record = item.get("result", {})
        replacement = latest[item["item"]].get("result", {})
        recovered_lost = (record.get("status") == "operation_lost" and head is not None
                          and record.get("head_sha") == head and replacement.get("head_sha") == head
                          and replacement.get("status") == "pass" and replacement.get("clean_worktree") is True)
        wall, limit = record.get("action_wall_seconds"), record.get("action_deadline_seconds")
        known = isinstance(wall, (int, float)) and isinstance(limit, (int, float))
        missed = record.get("reapi_status_code") == 4 or (
            isinstance(wall, (int, float)) and wall > 300) or (known and wall > limit)
        attempt_deadlines.append({"item": item["item"], "attempt": item.get("attempt", 1),
            "head_sha": record.get("head_sha"), "wall_seconds": wall, "deadline_seconds": limit,
            "designed_deadline_seconds": 300, "missed_designed_deadline": bool(missed),
            "measurement_known": known, "current_head": record.get("head_sha") == head,
            "driver": item.get("driver") or "legacy/unrecorded", "deadline_reason": item.get("deadline_reason"),
            **({"recovered_operation_lost": True} if recovered_lost else {})})
    current_misses = [record for record in attempt_deadlines if record["current_head"] and record["missed_designed_deadline"]]
    historical_misses = [record for record in attempt_deadlines if not record["current_head"] and record["missed_designed_deadline"]]
    if current_misses:
        problems.append("a current-head attempt missed the designed 300-second deadline")
    for record in attempt_deadlines:
        if record["current_head"] and not record["measurement_known"] and not record.get("recovered_operation_lost"):
            problems.append("missing attempt deadline measurement: " + record["item"])
        if record["current_head"] and record["deadline_seconds"] != 300 and (
            record["driver"] != "difftest.harness.run" or not record["deadline_reason"]
        ):
            problems.append("undocumented nonstandard deadline: " + record["item"])
    checks = keys + ["smoke-lean", "smoke-spark", "tests"]
    retained_smokes = []
    for key in checks:
        record = latest.get(key, {}).get("result", {})
        same_execution = record.get("head_sha") == head
        if key.startswith("smoke-") and not same_execution and head:
            arm = key.removeprefix("smoke-")
            inputs = latest.get(key, {}).get("sources")
            arm_items = [latest.get(name, {}) for name in keys if name.startswith(arm + "-")]
            wall = record.get("action_wall_seconds")
            same_execution = (isinstance(wall, (int, float)) and 0 <= wall <= 300
                and record.get("action_deadline_seconds") == 300
                and bool(inputs) and bool(arm_items) and all(
                item.get("sources") == inputs
                and item.get("result", {}).get("head_sha") == head
                and record.get("environment") is not None
                and item.get("result", {}).get("environment") == record.get("environment")
                and record.get("revision") is not None
                and item.get("result", {}).get("revision") == record.get("revision")
                for item in arm_items))
            if same_execution and record.get("status") == "pass" and record.get("clean_worktree") is True:
                retained_smokes.append({"item": key, "execution_head": record.get("head_sha"),
                                        "batch_head": head, "identical_sources": inputs,
                                        "environment": record["environment"], "revision": record["revision"]})
        if record.get("status") != "pass" or record.get("clean_worktree") is not True or not same_execution:
            problems.append("missing successful clean-head check: " + key)
        if key.startswith("smoke-") and (record.get("non_contract_exception_check") or {}).get("passed") is not True:
            problems.append("missing executed exception-path check: " + key)
    deadlines = []
    for key in keys:
        record = latest.get(key, {}).get("result", {})
        wall, limit = record.get("action_wall_seconds"), record.get("action_deadline_seconds")
        within = isinstance(wall, (int, float)) and isinstance(limit, (int, float)) and 0 <= wall <= limit
        deadlines.append({"item": key, "wall_seconds": wall, "deadline_seconds": limit,
                          "within_deadline": within})
        if not within:
            problems.append("missing or exceeded action deadline: " + key)
    environments = sorted({f"{record.get('environment')}@{record.get('revision')}" for record in batch})
    smokes = []
    for key in ("smoke-lean", "smoke-spark"):
        record = latest.get(key, {}).get("result", {})
        records = record.get("verdicts", [])
        smokes.append({"item": key, "case_ids": [value["id"] for value in records],
            "error_ids": [value["id"] for value in records if value.get("error")],
            "accepted": sum(value.get("pre") is True and value.get("post") is True for value in records),
            "pre_rejected": sum(value.get("pre") is False for value in records),
            "post_rejected": sum(value.get("pre") is True and value.get("post") is False for value in records),
            "original_build": record.get("original_build") is not None,
            "non_contract_exception_check": record.get("non_contract_exception_check"),
            "equivalence_axioms": record.get("equivalence_axioms", []),
            **{name: record[name] for name in ("compatibility_prelude", "original_axiom_audit", "assertion_policy", "runtime_library_policy",
                                             "total_precondition_arms", "precondition_rejection_skipped")
               if name in record}})
    return {"passed": not problems, "head_sha": head, "clean_worktree": bool(batch) and
            all(record.get("clean_worktree") is True for record in batch),
            "environments": environments, "shards": deadlines, "failures": problems, "smokes": smokes,
            **({"retained_smokes": retained_smokes} if retained_smokes else {}),
            "attempt_deadlines": attempt_deadlines, "current_deadline_misses": current_misses,
            "historical_deadline_misses": historical_misses,
            "unknown_attempt_deadlines": [record for record in attempt_deadlines if not record["measurement_known"]]}


def compare_runs(cases, arms, evidence, current_head):
    """Compare every prior complete snapshot's verdicts against the current full batch."""
    groups = {}
    for item in evidence:
        record = item.get("result", {})
        if item.get("smoke") or item.get("arm") not in arms or record.get("status") not in {"pass", "case_errors", "process_incomplete"}:
            continue
        head = record.get("head_sha")
        groups.setdefault(head, {}).setdefault((item["arm"], item["shard"]), []).append(item)
    comparisons = []
    current = {arm: {record["id"]: record for record in records} for arm, records in arms.items()}
    for head, shards in sorted(groups.items()):
        if head == current_head:
            continue
        prior = {arm: [record for (name, _), attempts in shards.items() if name == arm for record in merged_records(attempts)]
                 for arm in arms}
        try:
            for records in prior.values():
                verify_ids(cases, records)
        except ValueError:
            continue
        by_arm, differences = {}, []
        for arm, records in prior.items():
            identical = 0
            for before in records:
                after = current[arm][before["id"]]
                if before == after:
                    identical += 1
                else:
                    differences.append({"arm": arm, "id": before["id"], "prior": before, "current": after})
            by_arm[arm] = {"identical": identical, "differing": len(records) - identical}
        comparisons.append({"prior_head": head, "current_head": current_head, "by_arm": by_arm,
                            "identical": sum(record["identical"] for record in by_arm.values()),
                            "differing": len(differences), "differences": differences})
    return comparisons


def compare_baseline(cases, arms, baseline, current_head):
    """Compare all current verdicts with a retained committed population and verdict set."""
    current_cases = {case["id"]: case for case in cases}
    if (any(current_cases.get(case["id"]) != case for case in baseline["cases"])
            or set(baseline["verdicts"]) != set(arms)):
        raise ValueError("baseline population or arms differ")
    baseline_ids = {case["id"] for case in baseline["cases"]}
    retained = {arm: [record for record in records if record["id"] in baseline_ids]
                for arm, records in arms.items()}
    evidence = [{"arm": arm, "shard": 0, "smoke": False,
                 "result": {"status": "pass", "head_sha": baseline["head_sha"], "verdicts": records}}
                for arm, records in baseline["verdicts"].items()]
    for records in baseline["verdicts"].values():
        verify_ids(baseline["cases"], records)
    comparisons = compare_runs(baseline["cases"], retained, evidence, current_head)
    if len(comparisons) != 1:
        raise ValueError("baseline must precede the execution head")
    return {**comparisons[0], "committed_baseline_sha256": baseline["sha256"]}


def toolchain_lines(evidence):
    """Render only versions, invocations and compiler flags present in recorded attempts."""
    lines = set()
    for item in evidence:
        result = item.get("result", {})
        environment = f"{result.get('environment', 'unrecorded')}@{result.get('revision', 'unrecorded')}"
        if result.get("lean_version"):
            invocation = " ".join(result.get("lean_command", [])) or "unrecorded invocation"
            lines.add(f"Lean: {result['lean_version']}; Mathlib {result.get('mathlib_version', 'unrecorded')}; "
                      f"`{invocation}`; resolved `{environment}`.")
        if result.get("toolchain"):
            flags = " ".join(result.get("compile_flags", [])) or "unrecorded flags"
            lines.add(f"SPARK: {result['toolchain']}; SPARKlib {result.get('sparklib_version', 'unrecorded')}; "
                      f"`{flags}`; resolved `{environment}`.")
    return sorted(lines) or ["Tool versions and compile flags are unrecorded in the supplied evidence."]


def timing_description(output):
    """Keep historical report replay stable while using public prose for newly exported evidence."""
    if output.get("report_style") == "public":
        return "Each action and orchestration step records wall seconds in results.json. "
    return ("Each action and orchestration step records wall seconds in results.json; "
            f"steps over ten seconds have `tick-{output['tick']}:gate` ledger rows, "
            "with the item name in the size field. ")


def tree_observations(cases, arms):
    """Measure null-output and negative-value decisions without treating type bounds as Pre failures."""
    if not cases or cases[0].get("problem") != "bst_insert":
        return {}
    indexed = {arm: {v["id"]: v for v in records} for arm, records in arms.items()}
    empty = [c for c in cases if c["candidate"] is None]
    negative = [c for c in cases if int(c["input"]["v"]) < 0]
    return {"empty_candidates": len(empty),
            "empty_accepted_by_lean": sum(indexed["lean"][c["id"]].get("post") is True for c in empty),
            "empty_accepted_by_spark": sum(indexed["spark"][c["id"]].get("post") is True for c in empty),
            "negative_v_inputs": len({c["input_index"] for c in negative}),
            "negative_v_cases": len(negative),
            "negative_v_lean_pre_accepted": sum(indexed["lean"][c["id"]].get("pre") is True for c in negative),
            "negative_v_spark_excluded": sum(bool(indexed["spark"][c["id"]].get("bounds")) for c in negative)}


def report(args):
    """Regenerate complete portable results and the human-readable evidence report."""
    if args.results:
        data = json.loads(args.results.read_text())
        cases, arms, evidence = data["cases"], data["verdicts"], data["evidence"]
        state = {"problem": data["problem"], "seed": data["seed"], "steps": data["steps"],
                 "tick": data.get("tick", 157)}
        jobs = {}
    else:
        state = json.loads(args.state.read_text())
        cases = list(adapter(state["problem"]).generate(state["seed"]))
        arms = {arm: [] for arm in ("lean", "spark", "control")}
        evidence = []
        data = {"retained_evidence": [], "report_style": "public",
                "problem_description": getattr(adapter(state["problem"]), "DESCRIPTION", {})}
        jobs = state["jobs"]
    for key, attempts in jobs.items():
        for number, attempt in enumerate(attempts, 1):
            result = attempt.get("result", {})
            manifest = ROOT / ".grid/jobs" / attempt["job_id"] / "manifest.json"
            if result.get("action_deadline_seconds") is None and manifest.exists():
                measured = json.loads(manifest.read_text())
                result["action_deadline_seconds"] = measured["timeout"]
                result["reapi_status_code"] = measured.get("status_code")
            evidence.append(portable({"item": key, "attempt": number, **attempt}))
        latest = attempts[-1]
        result = latest.get("result", {})
        if result.get("status") not in {"pass", "case_errors", "process_incomplete"}:
            raise ValueError("unfinished or failed item: " + key)
        if not sources_match(latest, state["problem"]):
            if not args.reuse_reason or latest["smoke"] or latest["arm"] == "tests":
                raise ValueError("source inputs changed since item: " + key)
            data["retained_evidence"].append({"item": key,
                "reason": args.reuse_reason.read_text().strip(),
                "reviewed_head": command(["git", "rev-parse", "HEAD"]).stdout.strip(),
                "current_sources": sources(state["problem"], latest["arm"])})
        if latest["arm"] in arms and not latest["smoke"]:
            for attempt in attempts:
                record = attempt.get("result", {})
                if record.get("status") not in {"pass", "case_errors", "process_incomplete"}:
                    continue
                expected = [case for case in cases if case["input_index"] // 16 == attempt["shard"]
                            and (not attempt.get("case_ids") or case["id"] in attempt["case_ids"])]
                if digest(json.dumps(expected, sort_keys=True).encode()) != record["population_sha256"]:
                    raise ValueError("population hash differs: " + key)
            arms[latest["arm"]].extend(merged_records(attempts))
            source_name = "lean_spec.lean" if latest["arm"] == "lean" else "spark_spec.ada"
            original = ROOT / "algoveri_data" / state["problem"] / source_name
            if result["original_sha256"] != digest(original.read_bytes()):
                raise ValueError("original spec hash differs: " + key)
    summary = compare(cases, arms)
    for name in ("lean_pre_rejected_inputs", "lean_pre_rejected_cases"):
        data.pop(name, None)
    if not any(item["item"] == "tests" and item.get("result", {}).get("status") == "pass" for item in evidence):
        raise ValueError("unit tests missing")
    for records in arms.values():
        records.sort(key=lambda v: v["id"])
    if not args.results:
        before = command(["git", "show", args.base + ":algoveri_data/" + state["problem"] + "/spark_spec.ada"])
        if before.returncode:
            raise ValueError("could not read baseline SPARK source")
        after = (ROOT / "algoveri_data" / state["problem"] / "spark_spec.ada").read_bytes()
        data["spec_comparison"] = {"base": args.base,
            "compared_head": command(["git", "rev-parse", "HEAD"]).stdout.strip(),
            "before_sha256": digest(before.stdout.encode()), "after_sha256": digest(after),
            "identical": before.stdout.encode() == after}
    gate = gate_record(cases, evidence, summary)
    comparisons = compare_runs(cases, arms, evidence, gate["head_sha"])
    baseline_path = getattr(args, "baseline_results", None)
    if baseline_path and not args.results:
        raw = baseline_path.read_bytes()
        prior = json.loads(raw)
        if prior["problem"] != state["problem"]:
            raise ValueError("baseline problem differs")
        data["baseline"] = {"sha256": digest(raw), "head_sha": prior["gate"]["head_sha"],
                            "cases": prior["cases"], "verdicts": prior["verdicts"]}
    if data.get("baseline"):
        comparison = compare_baseline(cases, arms, data["baseline"], gate["head_sha"])
        comparisons.append(comparison)
        if comparison["differing"]:
            gate["failures"].append("verdicts differ from the committed baseline")
            gate["passed"] = False
    output = {**data, "schema": 4, "problem": state["problem"], "seed": state["seed"],
              "cases": cases, "verdicts": arms, **summary, "evidence": evidence,
              "steps": state["steps"], "tick": state.get("tick", 157), "gate": gate,
              "run_comparisons": comparisons, "tree_observations": tree_observations(cases, arms)}
    args.output.mkdir(parents=True, exist_ok=True)
    save(args.output / "results.json", output)
    precondition_lines = []
    if summary.get("lean_pre_rejected_cases"):
        precondition_lines = [f"Lean Pre rejected: **{summary['lean_pre_rejected_inputs']}** distinct inputs; "
                              f"**{summary['lean_pre_rejected_cases']}** candidate cases. "
                              "Only preconditions are compared for these cases.", ""]
    pre_scope = " Lean-accepted" if summary.get("lean_pre_rejected_cases") else ""
    lines = ["# " + state["problem"].replace("_", " ").capitalize() + " differential testing", "",
             f"Seed: `{state['seed']}`; inputs: {len({c['input_index'] for c in cases})}; candidate cases: {len(cases)}.",
             *precondition_lines,
             f"Original disagreements: **{len(summary['disagreements'])}**; "
             f"weakened-control disagreements: **{len(summary['control_disagreements'])}**; "
             f"machine-bound cases: **{len(summary['machine_bounds'])}**.", "",
             f"Representable{pre_scope} inputs rejected by SPARK Pre: **{summary['representable_inputs_rejected_by_spark_pre']}** "
             f"of **{summary['representable_inputs_tested']}** tested representable{pre_scope} inputs. "
             f"Case errors: **{len(summary['case_errors'])}**.", "",
             f"Designed 300-second deadline misses across all attempts: "
             f"**{len(gate['current_deadline_misses'])} current**, **{len(gate['historical_deadline_misses'])} historical**. "
             f"Unknown deadline measurements: **{len(gate['unknown_attempt_deadlines'])}**.", "",
             f"Gate passed: **{gate['passed']}**; execution head: `{gate['head_sha']}`; "
             f"clean worktree: `{gate['clean_worktree']}`.",
             "Resolved batch environments: " + ", ".join(f"`{name}`" for name in gate["environments"]) + ".", "",
             "Complete cases, separate pre/post verdicts, every disagreement and every scalar "
             "bound exclusion are in [results.json](results.json). This file is generated by the report command.", "",
             *toolchain_lines(evidence), "",
             output.get("problem_description", {}).get("representation", "Representation description unrecorded."), "",
             output.get("problem_description", {}).get("control", "Control description unrecorded."), "",
             "JSON-only replay recomputes comparisons and gate checks from supplied records. "
             "It trusts those records; it does not authenticate provenance or execute the judges.", "",
             "## Gate evidence", "", "| Item | Result | Head | Clean | Environment | Wall seconds |",
             "|---|---|---|---|---|---:|"]
    for item in evidence:
        result = item.get("result", {})
        lines.append(f"| {item['item']} attempt {item['attempt']} | {result.get('status')} | "
                     f"{result.get('head_sha')} | {result.get('clean_worktree')} | "
                     f"{result.get('environment')}@{result.get('revision')} | "
                     f"{result.get('action_wall_seconds')} |")
    if gate.get("retained_smokes"):
        lines += ["", "## Retained smoke inputs", "",
                  "These clean smoke executions have the same complete arm-source fingerprints "
                  "and resolved environment revisions as every corresponding batch shard. "
                  "Their recorded execution heads are retained.", "",
                  "| Smoke | Execution head | Batch head | Environment |", "|---|---|---|---|"]
        for item in gate["retained_smokes"]:
            lines.append(f"| {item['item']} | {item['execution_head']} | {item['batch_head']} | "
                         f"{item['environment']}@{item['revision']} |")
    lines += ["", "## Disagreements", ""]
    for record in summary["disagreements"]:
        lines.append("- `" + json.dumps(record, sort_keys=True) + "`")
    if not summary["disagreements"]:
        lines.append("The recorded cases have no original-spec disagreement.")
    if summary.get("targeted_controls"):
        lines += ["", "## Certificate controls", "", "| Weakened conjunct | Detecting cases |",
                  "|---|---|"]
        for target, detections in summary["targeted_controls"].items():
            lines.append(f"| {target} | {', '.join(detections) or 'UNCAUGHT'} |")
    first = next(iter(summary["control_disagreements"]), None)
    lines += ["", "## Seeded control example", "", "```json", json.dumps(first, indent=2), "```",
              "", "## Timing and scope", "",
              timing_description(output) +
              "The smoke evidence below lists the recorded contract decisions and error controls. "
              "The [earlier Lean baseline](../../lean_baseline/results.md) is a separate run. "
              "Finite test cases establish the reported observations, rather than universal equivalence of the two languages."]
    comparison = output.get("spec_comparison")
    if comparison:
        lines += ["", "## SPARK source check", "",
                  f"Compared `{comparison['base']}` with `{comparison['compared_head']}`: "
                  f"identical = `{comparison['identical']}`.",
                  f"Before SHA-256: `{comparison['before_sha256']}`. "
                  f"After SHA-256: `{comparison['after_sha256']}`."]
    if output.get("retained_evidence"):
        lines += ["", "## Retained batch results", "",
                  "The successful batch results retain their original snapshot SHAs. "
                  "The review rationale and current source hashes are recorded in results.json."]
    if summary["case_errors"]:
        lines += ["", "## Case errors", "", "```json", json.dumps(summary["case_errors"], indent=2), "```"]
    lines += ["", "## Smoke results", ""]
    for smoke in gate["smokes"]:
        lines += [f"- {smoke['item']}: {len(smoke['case_ids'])} records; {smoke['accepted']} accepted; "
                  f"{smoke['pre_rejected']} Pre rejections; {smoke['post_rejected']} Post rejections; "
                  f"{len(smoke['error_ids'])} error controls ({', '.join(smoke['error_ids'])})."]
        if smoke.get("total_precondition_arms"):
            lines.append("  Problem adapter declares total preconditions for: " + ", ".join(smoke["total_precondition_arms"]) + ".")
        if smoke.get("precondition_rejection_skipped"):
            lines.append("  Precondition-rejection smoke skipped for this arm: its precondition is declared total.")
        elif smoke.get("total_precondition_arms"):
            lines.append("  This " + smoke["item"].removeprefix("smoke-") +
                         " arm retains the precondition-rejection smoke.")
        if smoke["original_build"]:
            lines.append("  Original-body compilation recorded successfully.")
        if smoke["equivalence_axioms"]:
            lines.append("  Equivalence audits: " + "; ".join(smoke["equivalence_axioms"]) + ".")
        if smoke.get("compatibility_prelude"):
            prelude = smoke["compatibility_prelude"]
            lines.append(f"  Compatibility prelude: `{prelude['path']}`; SHA-256: `{prelude['sha256']}`; "
                         f"inserted after `{prelude['insert_after']}`.")
        for audit in smoke.get("original_axiom_audit", []):
            if audit["original_sorry_dependencies"]:
                lines.append(f"  `{audit['theorem']}` inherits `sorryAx` through unchanged original declarations: "
                             + ", ".join(audit["original_sorry_dependencies"]) + ".")
        if smoke.get("assertion_policy"):
            lines.append("  Runtime assertion policy: `" + smoke["assertion_policy"].strip().replace("\n", " ") + "`.")
        if smoke.get("runtime_library_policy"):
            library = smoke["runtime_library_policy"]
            lines.append(f"  Runtime library source: `{library['runtime_source']}`; "
                         f"normal SHA-256: `{library['original_spark_ads_sha256']}`; "
                         f"executable SHA-256: `{library['runtime_spark_ads_sha256']}`.")
            if library.get("assertion_policy"):
                lines.append("  Library assertion policy: `" + library["assertion_policy"].strip().replace("\n", " ")
                             + "`; scope: " + library["policy_scope"] + ".")
                lines.append(f"  Results JSON records {len(library['source_sha256'])} library source hashes "
                             "and the executable source selection.")
        if smoke["non_contract_exception_check"]:
            check = smoke["non_contract_exception_check"]
            lines.append(f"  Executed non-contract exception check: `{check['handler']}`; passed = `{check['passed']}`.")
    lines += ["", "## Shard deadlines", "", "| Shard | Wall seconds | Deadline seconds | Within deadline |",
              "|---|---:|---:|---|"]
    for shard in gate["shards"]:
        lines.append(f"| {shard['item']} | {shard['wall_seconds']} | {shard['deadline_seconds']} | {shard['within_deadline']} |")
    lines += ["", "## Every action attempt", "", "| Item | Attempt | Head | Driver | Wall seconds | Actual deadline | Missed designed 300 s |",
              "|---|---:|---|---|---:|---:|---|"]
    for attempt in gate["attempt_deadlines"]:
        lines.append(f"| {attempt['item']} | {attempt['attempt']} | {attempt['head_sha']} | {attempt['driver']} | {attempt['wall_seconds']} | "
                     f"{attempt['deadline_seconds']} | {attempt['missed_designed_deadline']} |")
    if any(attempt.get("recovered_operation_lost") for attempt in gate["attempt_deadlines"]):
        lines += ["", "Lost operations retried successfully at this head retain their failed status and unknown "
                  "timings. These unknown measurements do not fail the gate; measured deadline misses still do."]
    lines += ["", "## Prior-run verdict comparison", ""]
    for comparison in comparisons:
        lines += [f"Prior `{comparison['prior_head']}` versus current `{comparison['current_head']}`: "
                  f"**{comparison['identical']} identical**, **{comparison['differing']} differing** verdicts."]
        for arm, counts in sorted(comparison["by_arm"].items()):
            lines.append(f"- {arm}: {counts['identical']} identical; {counts['differing']} differing.")
        if comparison["differences"]:
            lines += ["", "```json", json.dumps(comparison["differences"], indent=2), "```"]
    if gate["failures"]:
        lines += ["", "## Gate failures", ""] + ["- " + problem for problem in gate["failures"]]
    observations = output["tree_observations"]
    if observations:
        lines += ["", "## Tree contract observations", "",
                  "Dafny additionally requires v >= 0. In SPARK, v and stored values use U64; "
                  "the original Pre is Is_Bst(T). Negative values are representation exclusions.",
                  f"Negative-v inputs: {observations['negative_v_inputs']}; cases: {observations['negative_v_cases']}; "
                  f"Lean Pre accepted: {observations['negative_v_lean_pre_accepted']}; "
                  f"SPARK excluded by bounds: {observations['negative_v_spark_excluded']}.",
                  "The insertion view equality requires v to belong to the result view, implying a nonempty result. "
                  f"Empty candidates: {observations['empty_candidates']}; accepted by Lean: "
                  f"{observations['empty_accepted_by_lean']}; accepted by SPARK: {observations['empty_accepted_by_spark']}. "
                  "The population's full pre/post comparisons above report any separation."]
    (args.output / "results.md").write_text("\n".join(lines) + "\n")
    print(json.dumps({key: len(summary[key]) for key in
                      ("disagreements", "control_disagreements", "machine_bounds")}))
    return int(not gate["passed"])


def main():
    """Dispatch grid workers and local orchestration or reporting commands."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["smoke", "batch", "tests", "report", "worker"])
    parser.add_argument("--problem", default="binary_search")
    parser.add_argument("--seed", type=int, default=157)
    parser.add_argument("--tick", type=int, default=157, help="Issue number for cost ledger attribution")
    parser.add_argument("--state", type=Path)
    parser.add_argument("--sparklib", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--results", type=Path, help="Regenerate reports solely from portable committed evidence")
    parser.add_argument("--baseline-results", type=Path, help="Retain and compare committed cases and all arm verdicts")
    parser.add_argument("--reuse-reason", type=Path, help="Document why changed failure handling preserves successful batch results")
    parser.add_argument("--base", default="78e16e9ee9076021e863ff41bac1de30ca2e39c8")
    parser.add_argument("--arm", choices=list(TOOLS))
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--retry", action="append", default=[])
    parser.add_argument("--rerun-batch", action="store_true", help="Run every judge shard at the current clean head, retaining prior evidence")
    parser.add_argument("--case-id", action="append", default=[])
    parser.add_argument("--action-deadline", type=int, default=300, help="Action deadline in seconds; minimum 30")
    parser.add_argument("--deadline-reason", type=Path, help="Required explanation file for any non-300-second action deadline")
    parser.add_argument("--process-timeout", type=int, default=280)
    args = parser.parse_args()
    if args.phase == "worker":
        try:
            if args.arm == "tests":
                started = time.monotonic()
                result = command([sys.executable, "-m", "unittest", "discover", "-s",
                                  "difftest/harness", "-p", "test_*.py", "-v"])
                counts = re.search(r"Ran (\d+) tests?", result.stderr)
                output = {"status": "pass" if not result.returncode and counts
                          and int(counts[1]) > 0 else "fail", "tests": int(counts[1]) if counts else 0,
                          "diagnostics": result.stdout + result.stderr,
                          "wall_seconds": round(time.monotonic() - started, 3)}
            else:
                output = execute(args.problem, args.arm, args.shard, args.seed, args.smoke, args.case_id, args.process_timeout)
        except Exception as exc:
            output = {"status": "fail", "cause": str(exc)}
        print(json.dumps(output))
        return 0
    if not args.state and not (args.phase == "report" and args.results):
        parser.error("--state is required")
    if args.action_deadline < 30:
        parser.error("--action-deadline must be at least 30 seconds")
    if args.phase == "report":
        if not args.output:
            parser.error("--output is required")
        return report(args)
    return run(args)


if __name__ == "__main__":
    sys.exit(main())
