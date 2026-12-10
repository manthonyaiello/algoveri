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


TOOLS = {"lean": "lean@1", "spark": "fsf@5", "control": "fsf@5", "tests": "lean@1"}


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
    if arm == "lean":
        paths += [ROOT / "difftest/harness/protocol.lean",
                  ROOT / "difftest/harness/exception_check.lean",
                  ROOT / "difftest/problems" / problem / "restatement.lean",
                  ROOT / "algoveri_data" / problem / "lean_spec.lean"]
    elif arm in {"spark", "control"}:
        paths += [ROOT / "difftest/harness/judge_io.ada",
                  ROOT / "difftest/harness/exception_check.ada",
                  ROOT / "difftest/problems" / problem / "spark_judge.ada",
                  ROOT / "algoveri_data" / problem / "spark_spec.ada"]
    else:
        paths += [ROOT / "difftest/harness/run.py", *sorted((ROOT / "difftest/harness").glob("test_*.py"))]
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


def submit(args, arm, shard, smoke, payload, case_ids=None):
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
    result = command(["grid", "job", "run", "--tools", TOOLS[arm], "--up-to", "1",
                      "--timeout", str(args.action_deadline), "--detach", "--", *argv])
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
        portable.update(status="uncollected", cause=result.stderr)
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
            full_rerun = args.phase == "batch" and args.rerun_batch and arm != "tests"
            if key in args.retry or (full_rerun and attempts):
                status = attempts[-1].get("result", {}).get("status") if attempts else None
                changed = attempts and attempts[-1].get("sources") != sources(args.problem, arm)
                if status in {None, "uncollected"} or (status == "pass" and not changed and not full_rerun):
                    raise ValueError("retry requires failure or changed source inputs: " + key)
                if not full_rerun:
                    retry_ids = retry_cases(attempts, status)
            elif attempts:
                if attempts[-1].get("result", {}).get("status") == "pass" and not sources_match(attempts[-1], args.problem):
                    raise ValueError("source inputs changed; explicitly retry " + key)
                continue
            job = submit(args, arm, shard, smoke, payload, retry_ids)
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
    for case in cases:
        case_id = case["id"]
        for arm in arms:
            record = indexed[arm][case_id]
            if record.get("error"):
                errors.append({"arm": arm, **record})
        reference = indexed["lean"][case_id]
        if reference.get("error"):
            continue
        if reference["pre"] is not True:
            raise ValueError("generator produced an input outside the Lean precondition")
        expected_post = case.get("expected_post", case["candidate"] == case["correct"])
        if type(expected_post) is not bool or reference["post"] != expected_post:
            raise ValueError("generator's oracle disagrees with Lean: " + case_id)
        for arm, destination in (("spark", disagreements), ("control", controls)):
            other = indexed[arm][case_id]
            if other.get("error"):
                continue
            if other.get("bounds"):
                if arm == "spark":
                    bounds.append({"id": case_id, "bounds": other["bounds"]})
                continue
            if arm == "spark":
                input_id = case.get("input_index", case_id)
                tested_inputs.add(input_id)
                if other["pre"] is False:
                    rejected_inputs.add(input_id)
            if reference["pre"] != other["pre"] or reference["post"] != other["post"]:
                destination.append({"id": case_id, "lean": reference, arm: other})
    caught = any(record["lean"]["pre"] and record["control"]["pre"]
                 and record["lean"]["post"] is False and record["control"]["post"] is True
                 for record in controls)
    return {"disagreements": disagreements, "control_disagreements": controls,
            "machine_bounds": bounds, "control_caught": caught, "case_errors": errors,
            "representable_inputs_tested": len(tested_inputs),
            "representable_inputs_rejected_by_spark_pre": len(rejected_inputs)}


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
    if summary["case_errors"]:
        problems.append("population has case errors")
    if len(batch) != len(keys) or len(heads) != 1 or not heads[0]:
        problems.append("full batch did not run at one head")
    head = heads[0] if len(heads) == 1 else None
    attempt_deadlines = []
    for item in evidence:
        record = item.get("result", {})
        wall, limit = record.get("action_wall_seconds"), record.get("action_deadline_seconds")
        known = isinstance(wall, (int, float)) and isinstance(limit, (int, float))
        missed = record.get("reapi_status_code") == 4 or (
            isinstance(wall, (int, float)) and wall > 300) or (known and wall > limit)
        attempt_deadlines.append({"item": item["item"], "attempt": item.get("attempt", 1),
            "head_sha": record.get("head_sha"), "wall_seconds": wall, "deadline_seconds": limit,
            "designed_deadline_seconds": 300, "missed_designed_deadline": bool(missed),
            "measurement_known": known, "current_head": record.get("head_sha") == head,
            "driver": item.get("driver", "legacy/unrecorded"), "deadline_reason": item.get("deadline_reason")})
    current_misses = [record for record in attempt_deadlines if record["current_head"] and record["missed_designed_deadline"]]
    historical_misses = [record for record in attempt_deadlines if not record["current_head"] and record["missed_designed_deadline"]]
    if current_misses:
        problems.append("a current-head attempt missed the designed 300-second deadline")
    for record in attempt_deadlines:
        if record["current_head"] and not record["measurement_known"]:
            problems.append("missing attempt deadline measurement: " + record["item"])
        if record["current_head"] and record["deadline_seconds"] != 300 and (
            record["driver"] != "difftest.harness.run" or not record["deadline_reason"]
        ):
            problems.append("undocumented nonstandard deadline: " + record["item"])
    checks = keys + ["smoke-lean", "smoke-spark", "tests"]
    for key in checks:
        record = latest.get(key, {}).get("result", {})
        if record.get("status") != "pass" or record.get("clean_worktree") is not True or record.get("head_sha") != head:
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
            "equivalence_axioms": record.get("equivalence_axioms", [])})
    return {"passed": not problems, "head_sha": head, "clean_worktree": bool(batch) and
            all(record.get("clean_worktree") is True for record in batch),
            "environments": environments, "shards": deadlines, "failures": problems, "smokes": smokes,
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


def report(args):
    """Regenerate complete portable results and the human-readable evidence report."""
    if args.results:
        data = json.loads(args.results.read_text())
        cases, arms, evidence = data["cases"], data["verdicts"], data["evidence"]
        state = {"problem": data["problem"], "seed": data["seed"], "steps": data["steps"]}
        jobs = {}
    else:
        state = json.loads(args.state.read_text())
        cases = list(adapter(state["problem"]).generate(state["seed"]))
        arms = {arm: [] for arm in ("lean", "spark", "control")}
        evidence = []
        data = {"retained_evidence": []}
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
    output = {**data, "schema": 4, "problem": state["problem"], "seed": state["seed"],
              "cases": cases, "verdicts": arms, **summary, "evidence": evidence,
              "steps": state["steps"], "gate": gate, "run_comparisons": comparisons}
    args.output.mkdir(parents=True, exist_ok=True)
    save(args.output / "results.json", output)
    lines = ["# " + state["problem"].replace("_", " ").capitalize() + " differential testing", "",
             f"Seed: `{state['seed']}`; inputs: {len({c['input_index'] for c in cases})}; candidate cases: {len(cases)}.",
             f"Original disagreements: **{len(summary['disagreements'])}**; "
             f"weakened-control disagreements: **{len(summary['control_disagreements'])}**; "
             f"machine-bound cases: **{len(summary['machine_bounds'])}**.", "",
             f"Representable inputs rejected by SPARK Pre: **{summary['representable_inputs_rejected_by_spark_pre']}** "
             f"of **{summary['representable_inputs_tested']}** tested representable inputs. "
             f"Case errors: **{len(summary['case_errors'])}**.", "",
             f"Designed 300-second deadline misses across all attempts: "
             f"**{len(gate['current_deadline_misses'])} current**, **{len(gate['historical_deadline_misses'])} historical**. "
             f"Unknown deadline measurements: **{len(gate['unknown_attempt_deadlines'])}**.", "",
             f"Gate passed: **{gate['passed']}**; execution head: `{gate['head_sha']}`; "
             f"clean worktree: `{gate['clean_worktree']}`.",
             "Resolved batch environments: " + ", ".join(f"`{name}`" for name in gate["environments"]) + ".", "",
             "Complete cases, separate pre/post verdicts, every disagreement and every scalar "
             "bound exclusion are in [results.json](results.json). This file is generated by the report command.", "",
             "Lean/Mathlib 4.36.0 runs through `lean --run` on `lean@1`. "
             "SPARK uses `fsf@5` and SPARKlib 16.1.0, with `-gnat2022 -gnata -gnato`.",
             "Lean position i maps to vector index i + 1; the boundary remains zero-based. "
             "Lean Int maps to Int32; result Nat maps to Natural. "
             "Machine bounds following Verus are exclusions, rather than disagreements.", "",
             "The weakened control keeps the precondition and boundary-size clause, dropping both partition clauses.", "",
             "## Gate evidence", "", "| Item | Result | Head | Clean | Environment | Wall seconds |",
             "|---|---|---|---|---|---:|"]
    for item in evidence:
        result = item.get("result", {})
        lines.append(f"| {item['item']} attempt {item['attempt']} | {result.get('status')} | "
                     f"{result.get('head_sha')} | {result.get('clean_worktree')} | "
                     f"{result.get('environment')}@{result.get('revision')} | "
                     f"{result.get('action_wall_seconds')} |")
    lines += ["", "## Disagreements", ""]
    for record in summary["disagreements"]:
        lines.append("- `" + json.dumps(record, sort_keys=True) + "`")
    if not summary["disagreements"]:
        lines.append("The recorded cases have no original-spec disagreement.")
    first = next(iter(summary["control_disagreements"]), None)
    lines += ["", "## Seeded control example", "", "```json", json.dumps(first, indent=2), "```",
              "", "## Timing and scope", "",
              "Each action and orchestration step records wall seconds in results.json; "
              "steps over ten seconds have `tick-157:gate` ledger rows, with the item name in the size field. "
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
        if smoke["original_build"]:
            lines.append("  Original-body compilation recorded successfully.")
        if smoke["equivalence_axioms"]:
            lines.append("  Equivalence audits: " + "; ".join(smoke["equivalence_axioms"]) + ".")
        if smoke["non_contract_exception_check"]:
            check = smoke["non_contract_exception_check"]
            lines.append(f"  Executed non-contract exception check: `{check['handler']}`; passed = `{check['passed']}`.")
    lines += ["", "## Shard deadlines", "", "| Shard | Wall seconds | Deadline seconds | Within deadline |",
              "|---|---:|---:|---|"]
    for shard in gate["shards"]:
        lines.append(f"| {shard['item']} | {shard['wall_seconds']} | {shard['deadline_seconds']} | {shard['within_deadline']} |")
    lines += ["", "## Every action attempt", "", "| Item | Attempt | Head | Wall seconds | Actual deadline | Missed designed 300 s |",
              "|---|---:|---|---:|---:|---|"]
    for attempt in gate["attempt_deadlines"]:
        lines.append(f"| {attempt['item']} | {attempt['attempt']} | {attempt['head_sha']} | {attempt['wall_seconds']} | "
                     f"{attempt['deadline_seconds']} | {attempt['missed_designed_deadline']} |")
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
