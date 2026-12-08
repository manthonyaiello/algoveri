#!/usr/bin/env python3
"""Elaborate unchanged original Lean specs through resumable grid actions."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = "difftest/lean_baseline/check.py"
SMOKE = "lean --version && python3 --version && lean algoveri_data/binary_search/lean_spec.lean"
SUCCESS = {"pass", "sorry_only", "warnings"}
PRELUDE = "difftest/lean_baseline/compatibility.lean"
COMPATIBILITY_PROBLEMS = {"bubble_sort", "insertion_sort", "k_smallest", "merge_sort", "quick_sort"}


def command(argv, timeout=None):
    """Capture a command without a shell, optionally bounding its runtime."""
    return subprocess.run(argv, cwd=ROOT, text=True, capture_output=True, timeout=timeout)


def git(*argv):
    """Return checked git output, rejecting failed provenance checks."""
    result = command(["git", *argv])
    if result.returncode:
        raise RuntimeError("git check failed: " + result.stderr.strip())
    return result.stdout


def provenance():
    """Check the actual revision and tracked and untracked worktree cleanliness."""
    status = git("status", "--porcelain", "--untracked-files=all")
    return {"head_sha": git("rev-parse", "HEAD").strip(), "clean_worktree": not bool(status),
            "git_status_porcelain": status}


def diagnostic_status(returncode, output):
    """Distinguish elaboration errors, signals, and additional warning messages."""
    if returncode < 0 or returncode >= 128:
        return "crash"
    if returncode:
        return "elaboration_error"
    lines = [line for line in output.splitlines() if line.strip()]
    if not lines:
        return "pass"
    if all(re.search(r"warning: declaration uses [`'‘]sorry[`'’]$", line) for line in lines):
        return "sorry_only"
    return "warnings"


def compatibility(problem):
    """Describe the compatibility prelude required by the observed failing specs."""
    if problem not in COMPATIBILITY_PROBLEMS:
        return None
    return {"path": PRELUDE, "sha256": hashlib.sha256((ROOT / PRELUDE).read_bytes()).hexdigest(),
            "definition": "def List.Sorted := @List.Pairwise", "insert_after": "import Mathlib"}


def compatibility_source(original, prelude):
    """Insert the prelude after the import without changing any original bytes."""
    first, newline, body = original.partition(b"\n")
    if first != b"import Mathlib" or not newline:
        raise RuntimeError("compatibility insertion requires an initial import Mathlib line")
    return first + newline + prelude + b"\n" + body


def worker(problem, version):
    """Measure one original using installed Lean and prebuilt Mathlib only."""
    source = ROOT / "algoveri_data" / problem / "lean_spec.lean"
    result = {"problem": problem, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    started = time.monotonic()
    try:
        lean = command(["lean", "--version"], timeout=10)
        result["lean_version"] = lean.stdout.strip()
        result["mathlib_version"] = os.environ.get("GRID_MATHLIB_VERSION")
        mathlib = os.environ.get("GRID_MATHLIB_ROOT")
        if (lean.returncode or not re.search(rf"\bversion {re.escape(version)}\b", lean.stdout)
                or result["mathlib_version"] != "v" + version
                or not mathlib or not Path(mathlib).is_dir() or not os.environ.get("LEAN_PATH")):
            raise RuntimeError("installed Lean/Mathlib environment differs from the request")
        prelude = compatibility(problem)
        with tempfile.TemporaryDirectory(prefix=".lean-baseline-", dir=ROOT) as directory:
            target = source
            if prelude:
                target = Path(directory) / "lean_spec.lean"
                target.write_bytes(compatibility_source(source.read_bytes(), (ROOT / PRELUDE).read_bytes()))
                result["compatibility_prelude"] = prelude
                result["checked_source"] = str(target.relative_to(ROOT))
                result["checked_source_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
            started = time.monotonic()
            checked = command(["lean", str(target.relative_to(ROOT))], timeout=90)
        output = checked.stdout + checked.stderr
        result.update(returncode=checked.returncode, stdout=checked.stdout, stderr=checked.stderr,
                      status=diagnostic_status(checked.returncode, output))
        if re.search(r"unknown module prefix|object file .* does not exist|failed to open.*Mathlib",
                     output, re.IGNORECASE):
            raise RuntimeError("Mathlib modules are unavailable")
    except subprocess.TimeoutExpired as exc:
        result.update(status="timeout", cause="Lean subprocess exceeded its time limit",
                      stdout=(exc.stdout or b"").decode() if isinstance(exc.stdout, bytes) else exc.stdout or "",
                      stderr=(exc.stderr or b"").decode() if isinstance(exc.stderr, bytes) else exc.stderr or "")
    except (OSError, RuntimeError) as exc:
        result.update(status="environment_error", cause=str(exc))
    result["wall_seconds"] = round(time.monotonic() - started, 3)
    print(json.dumps(result))


def save(path, state):
    """Atomically checkpoint submitted jobs and collected results."""
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(state, indent=2) + "\n")
    temporary.replace(path)


def manifest(job):
    """Read grid's local manifest copy without exporting machine-specific fields."""
    return json.loads((ROOT / ".grid" / "jobs" / job / "manifest.json").read_text())


def major_tools(value):
    """Parse a Lean environment selector pinned to its major version."""
    if not re.fullmatch(r"lean@[1-9][0-9]*", value):
        raise argparse.ArgumentTypeError("use a major version pin such as lean@1")
    return value


def environment_matches(tools, record):
    """Match a requested major version against grid's resolved environment."""
    name, _, major = tools.partition("@")
    return (record["environment"] == name
            and str(record["environment_revision"]).split(".")[0] == major)


def execution_seconds(record):
    """Compute worker action wall time from REAPI execution timestamps."""
    stamps = record.get("timestamps", {})
    start, end = stamps.get("execution_start"), stamps.get("execution_completed")
    if start is None or end is None:
        return None
    return round(end["seconds"] - start["seconds"] + (end["nanos"] - start["nanos"]) / 1e9, 3)


def collect_payload(job, problem=None):
    """Separate terminal action failures from retryable collection errors."""
    checked = command(["grid", "job", "collect", job])
    record = manifest(job)
    result = {"head_sha": record["sha"], "clean_worktree": not record["dirty"],
              "grid_environment": record["environment"], "grid_revision": record["environment_revision"],
              "toolchain": record.get("toolchain"), "action_wall_seconds": execution_seconds(record),
              "cached_result": record.get("cached_result"), "collection_returncode": checked.returncode,
              "exit_code": record.get("exit_code")}
    if record.get("created") and record.get("timestamps", {}).get("worker_completed"):
        end = record["timestamps"]["worker_completed"]
        start = datetime.fromisoformat(record["created"].replace("Z", "+00:00")).timestamp()
        result["submission_wall_seconds"] = round(end["seconds"] + end["nanos"] / 1e9 - start, 3)
    if not record.get("collected"):
        result.update(status="uncollected", cause=checked.stderr.strip() or "collection did not finish")
    elif record.get("status_code") == 4:
        result.update(status="timeout", cause=record.get("status_message") or "grid action deadline exceeded")
    elif record.get("status_code") or record.get("exit_code"):
        code = record.get("exit_code")
        result.update(status="crash" if code is not None and (code < 0 or code >= 128) else "action_error",
                      cause=record.get("status_message") or f"worker exited {code}",
                      stdout=checked.stdout, stderr=checked.stderr)
    elif problem is None:
        result.update(status="pass", stdout=checked.stdout, stderr=checked.stderr)
    else:
        try:
            payload = json.loads(checked.stdout)
            if payload["problem"] != problem or "status" not in payload:
                raise ValueError("unexpected worker payload")
            result.update(payload)
        except (ValueError, KeyError, TypeError):
            result.update(status="protocol_error", cause="worker returned no valid result",
                          stdout=checked.stdout, stderr=checked.stderr)
    result.setdefault("wall_seconds", result["action_wall_seconds"])
    return result


def collection_failure(exc):
    """Represent an item-local collection exception without claiming provenance."""
    return {"status": "uncollected", "cause": "collection metadata or transport failed: " + type(exc).__name__,
            "head_sha": None, "clean_worktree": None, "wall_seconds": None, "action_wall_seconds": None}


def collect(job, problem=None):
    """Keep missing manifests and transport exceptions local to their action."""
    try:
        return collect_payload(job, problem)
    except Exception as exc:
        return collection_failure(exc)


def log_cost(record, name, size, seconds):
    """Log a measured step once, returning any ledger error without raising it."""
    if seconds is None or seconds < 10 or record.get("cost_logged"):
        return None
    try:
        logged = command(["cost-row", "-r", "algoveri", name, size, str(seconds)])
        record["cost_logged"] = logged.returncode == 0
        if logged.returncode:
            record["cost_error"] = logged.stderr.strip() or "cost-row exited nonzero"
        else:
            record.pop("cost_error", None)
    except OSError as exc:
        record.update(cost_logged=False, cost_error=type(exc).__name__)
    return record.get("cost_error")


def smoke_step(state):
    """Record smoke timing and provenance from the submitting action's manifest."""
    result = state["smoke"]["result"]
    for step in state["steps"]:
        if step["phase"] == "smoke":
            step.setdefault("collection_head_sha", step["head_sha"])
            step["head_sha"] = result.get("head_sha")
            step["clean_worktree"] = result.get("clean_worktree")
    existing = next((step for step in state["steps"] if step["phase"] == "smoke-action"), None)
    if existing is not None:
        return existing
    step = {"phase": "smoke-action", "head_sha": result.get("head_sha"),
            "clean_worktree": result.get("clean_worktree"),
            "wall_seconds": result.get("submission_wall_seconds"), "new_actions": 1, "newly_collected": 1,
            "timing": "grid manifest created to worker_completed"}
    state["steps"].append(step)
    return step


def submit(tools, argv):
    """Submit one detached, unpinned grid action at one vCPU."""
    checked = command(["grid", "job", "run", "--tools", tools, "--up-to", "1",
                       "--timeout", "120", "--detach", "--", *argv])
    match = re.search(r"^job-[a-f0-9-]+$", checked.stdout, re.MULTILINE)
    if checked.returncode or not match:
        raise RuntimeError("submission failed; existing jobs retained: " + checked.stderr.strip())
    return match.group()


def run(args):
    """Run a smoke or queue the population, retaining results and explicit retries."""
    checked = provenance()
    if not checked["clean_worktree"]:
        raise RuntimeError("commit changes before submitting a clean gate")
    hashes = {p.parent.name: hashlib.sha256(p.read_bytes()).hexdigest()
              for p in sorted((ROOT / "algoveri_data").glob("*/lean_spec.lean"))}
    if args.state.exists():
        state = json.loads(args.state.read_text())
        if (state.get("schema") != 2 or state["sources"] != hashes
                or state["tools"] != args.tools or state["version"] != args.version):
            raise RuntimeError("checkpoint has different sources, schema or toolchain; use a new file")
    else:
        state = {"schema": 2, "tools": args.tools, "version": args.version,
                 "sources": hashes, "jobs": {}, "steps": []}
    if state.get("smoke", {}).get("result"):
        smoke_step(state)
    started, new_actions, collected = time.monotonic(), 0, 0
    cost_errors = []
    step = {"phase": args.phase, **checked}
    save(args.state, state)
    try:
        if args.phase == "smoke":
            job = args.job or state.get("smoke", {}).get("job_id")
            if job is None:
                job = submit(args.tools, ["sh", "-c", SMOKE])
                new_actions += 1
            state["smoke"] = {"job_id": job}
            save(args.state, state)
            record = manifest(job)
            if record["argv"] != ["sh", "-c", SMOKE] or not environment_matches(args.tools, record):
                raise RuntimeError("smoke job does not match the requested action/environment")
            source = git("show", record["sha"] + ":algoveri_data/binary_search/lean_spec.lean")
            if hashlib.sha256(source.encode()).hexdigest() != hashes["binary_search"]:
                raise RuntimeError("smoke source differs from the population")
            result = collect(job)
            if not result["clean_worktree"]:
                result.update(status="provenance_error", cause="smoke snapshot was dirty")
            if not re.search(rf"version {re.escape(args.version)}\b", result.get("stdout", "")):
                result.update(status="environment_error", cause="smoke did not report the requested Lean")
            state["smoke"]["result"] = result
            action_step = smoke_step(state)
            error = log_cost(action_step, "lean-baseline-smoke-action", "1 action", action_step["wall_seconds"])
            if error:
                cost_errors.append(error)
            step.update(head_sha=result.get("head_sha"), clean_worktree=result.get("clean_worktree"),
                        collection_head_sha=checked["head_sha"])
            collected += 1
            if result["status"] not in SUCCESS:
                raise RuntimeError("smoke failed; stop and report: " + result.get("cause", result["status"]))
        elif args.phase == "tests":
            previous = state.get("regression_tests")
            if previous:
                state.setdefault("regression_history", []).append(previous)
            job = submit(args.tools, ["python3", "-m", "unittest", "discover", "-s",
                                      "difftest/lean_baseline", "-p", "test_check.py", "-v"])
            new_actions += 1
            state["regression_tests"] = {"job_id": job, "submission": checked}
            save(args.state, state)
            result = collect(job)
            state["regression_tests"].update(result)
            collected += result["status"] != "uncollected"
            error = log_cost(state["regression_tests"], "lean-baseline-regressions", "1 action",
                             result.get("submission_wall_seconds"))
            if error:
                cost_errors.append(error)
            if result["status"] not in SUCCESS:
                return 1
        else:
            if state.get("smoke", {}).get("result", {}).get("status") not in SUCCESS:
                raise RuntimeError("successful bounded smoke required before batch")
            for problem in args.retry:
                attempts = state["jobs"].get(problem, [])
                if not attempts or attempts[-1].get("result", {}).get("status") in SUCCESS | {None, "uncollected"}:
                    raise RuntimeError("retry requires a terminal failed action: " + problem)
            for problem in hashes:
                attempts = state["jobs"].setdefault(problem, [])
                if attempts and problem not in args.retry:
                    continue
                job = submit(args.tools, ["python3", SCRIPT, "worker", problem, "--version", args.version])
                attempt = {"job_id": job, "submission": checked}
                prelude = compatibility(problem)
                if prelude:
                    attempt["compatibility_prelude"] = prelude
                attempts.append(attempt)
                new_actions += 1
                save(args.state, state)
            pending = {p: attempts[-1] for p, attempts in state["jobs"].items()
                       if "result" not in attempts[-1] or attempts[-1]["result"]["status"] == "uncollected"}
            with ThreadPoolExecutor(max_workers=8) as pool:
                futures = {pool.submit(collect, attempt["job_id"], p): p for p, attempt in pending.items()}
                for future in as_completed(futures):
                    problem = futures[future]
                    try:
                        result = future.result()
                    except Exception as exc:
                        result = collection_failure(exc)
                    if result.get("source_sha256", hashes[problem]) != hashes[problem]:
                        result.update(status="provenance_error", cause="returned source hash differs")
                    if result.get("clean_worktree") is False:
                        result.update(status="provenance_error", cause="grid snapshot was dirty")
                    expected_prelude = state["jobs"][problem][-1].get("compatibility_prelude")
                    if result["status"] in SUCCESS and result.get("compatibility_prelude") != expected_prelude:
                        result.update(status="provenance_error", cause="returned compatibility prelude differs")
                    error = log_cost(result, "lean-baseline-action:" + problem, "1 action",
                                     result.get("wall_seconds"))
                    if error:
                        cost_errors.append(error)
                    state["jobs"][problem][-1]["result"] = result
                    collected += result["status"] != "uncollected"
                    save(args.state, state)
            counts = Counter(attempts[-1].get("result", {}).get("status", "uncollected")
                             for attempts in state["jobs"].values())
            print(json.dumps({"population": len(hashes), "results": dict(counts)}))
            if any(status not in SUCCESS for status in counts):
                return 1
        return 1 if cost_errors else 0
    finally:
        primary_error = sys.exc_info()[1]
        elapsed = round(time.monotonic() - started, 3)
        step.update(wall_seconds=elapsed, new_actions=new_actions, newly_collected=collected)
        error = log_cost(step, "lean-baseline-" + args.phase,
                         f"{new_actions} actions submitted; {collected} collected", elapsed)
        state["steps"].append(step)
        save(args.state, state)
        if error:
            if primary_error is None:
                raise RuntimeError("cost-row failed: " + error)
            print("Additional cost-row failure: " + error, file=sys.stderr)


def report(args):
    """Render each result with its actual snapshot, cleanliness, diagnostics and time."""
    state = json.loads(args.state.read_text())
    if state.get("smoke", {}).get("result"):
        smoke_step(state)
    resolutions = sorted({(attempt["result"]["grid_environment"], str(attempt["result"]["grid_revision"]))
                          for attempts in state["jobs"].values() for attempt in attempts
                          if "grid_revision" in attempt.get("result", {})})
    latest = {problem: (attempts[-1].get("result", {}) if attempts else {})
              for problem, attempts in state["jobs"].items()}
    counts = Counter(latest.get(problem, {}).get("status", "uncollected") for problem in state["sources"])
    successes = sum(count for status, count in counts.items() if status in SUCCESS)
    applied = sorted({problem for problem, attempts in state["jobs"].items()
                      if any(attempt.get("compatibility_prelude")
                             or attempt.get("result", {}).get("compatibility_prelude") for attempt in attempts)})
    lines = ["# Original Lean elaboration baseline", "",
             f"Latest results: {successes}/{len(state['sources'])} elaborate successfully. "
             + ", ".join(f"{name}={count}" for name, count in sorted(counts.items())) + ".",
             f"Grid environment selector: `{state['tools']}`; Lean/Mathlib: `v{state['version']}`.",
             "Recorded environment resolutions: " + ", ".join(
                 f"`{name}` revision `{revision}`" for name, revision in resolutions) + ".",
             "One unpinned action per unchanged original, 1 vCPU, 120 s action limit; Lean limit 90 s.",
             "Wall seconds measure Lean elaboration, or the action when the worker cannot return a measurement.",
             "Action seconds include worker startup and version checks.",
             "`sorry_only` means only sorry warnings; `warnings` means successful elaboration with other diagnostics.",
             "Heads and cleanliness below come from each action's grid manifest, not the report revision.", "",
             "## Recorded compatibility deviation", "",
             (f"`{PRELUDE}` supplies `def List.Sorted := @List.Pairwise` after `import Mathlib` "
              "in a temporary copy, before the original declarations. Original files stay byte for byte unchanged. "
              "This restores the relational sortedness definition authorized on "
              "[#155](https://github.com/manthonyaiello/algoveri/issues/155). "
              "Applied only to: " + ", ".join(f"`{p}`" for p in applied) + ".")
             if applied else "No compatibility prelude was applied in these results.",
             "Temporary-copy diagnostic line numbers include the inserted prelude.", "",
             "| Problem | Result | Wall seconds | Action seconds | Head | Clean |",
             "|---|---|---:|---:|---|---|"]
    details = []
    for problem in state["sources"]:
        attempts = state["jobs"].get(problem, [])
        result = attempts[-1].get("result", {}) if attempts else {}
        status = result.get("status", "uncollected")
        lines.append(f"| {problem} | {status} | {result.get('wall_seconds', '—')} | "
                     f"{result.get('action_wall_seconds', '—')} | {result.get('head_sha', '—')} | "
                     f"{result.get('clean_worktree', '—')} |")
        for index, attempt in enumerate(attempts, 1):
            recorded = attempt.get("result", {})
            prelude = recorded.get("compatibility_prelude") or attempt.get("compatibility_prelude")
            details.extend(["", f"## {problem}: attempt {index}", "",
                            f"Job `{attempt['job_id']}`; status `{recorded.get('status', 'uncollected')}`; "
                            f"head `{recorded.get('head_sha')}`; clean `{recorded.get('clean_worktree')}`; "
                            f"wall {recorded.get('wall_seconds')} s; action {recorded.get('action_wall_seconds')} s.",
                            (f"Prelude `{prelude['path']}`; SHA-256 `{prelude['sha256']}`; "
                             f"`{prelude['definition']}`.") if prelude else "Prelude: none."])
            if recorded.get("status") not in {"pass", "sorry_only"}:
                details.extend(["", "```text", (recorded.get("cause", "") + "\n"
                                + recorded.get("stdout", "") + recorded.get("stderr", "")).strip()
                                or "No result collected.", "```"])
    lines.extend(["", "## Run wall times", ""])
    for step in state["steps"]:
        lines.append(f"- {step['phase']}: {step['wall_seconds']} s; head `{step['head_sha']}`; "
                     f"clean `{step['clean_worktree']}`; submitted {step['new_actions']}; "
                     f"collected {step['newly_collected']}; cost logged: "
                     f"{step.get('cost_logged', 'under ten seconds')}.")
        if step.get("collection_head_sha"):
            lines.append(f"  Collected at `{step['collection_head_sha']}`; submission head is the head above.")
        if step.get("timing"):
            lines.append("  Timing: " + step["timing"] + ".")
        if step.get("cost_error"):
            lines.append("  Ledger error: " + step["cost_error"])
    lines.extend(["", "## Regression checks", ""])
    for test in state.get("regression_history", []) + ([state["regression_tests"]]
                                                     if state.get("regression_tests") else []):
        lines.extend([f"Job `{test['job_id']}`; head `{test.get('head_sha')}`; "
                      f"clean `{test.get('clean_worktree')}`; exit `{test.get('exit_code', test.get('status'))}`; "
                      f"wall {test.get('wall_seconds')} s.", "", "```text",
                      (test.get("stdout", "") + test.get("stderr", "")).strip(), "```", ""])
    lines.extend(["", "## Cost ledger rows", ""])
    for step in state["steps"]:
        if step.get("cost_logged"):
            lines.append(f"- `lean-baseline-{step['phase']}`: {step['wall_seconds']} s.")
    for problem, attempts in state["jobs"].items():
        for index, attempt in enumerate(attempts, 1):
            result = attempt.get("result", {})
            if result.get("cost_logged"):
                lines.append(f"- `lean-baseline-action:{problem}`, attempt {index}: {result['wall_seconds']} s.")
    args.output.write_text("\n".join(lines + details) + "\n")
    if getattr(args, "json_output", None):
        args.json_output.write_text(json.dumps(state, indent=2) + "\n")


def main():
    """Parse local orchestration, reporting and the remote worker entry point."""
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="phase", required=True)
    remote = sub.add_parser("worker")
    remote.add_argument("problem")
    remote.add_argument("--version", default="4.36.0")
    for phase in ("smoke", "batch", "tests", "report"):
        local = sub.add_parser(phase)
        local.add_argument("--state", type=Path, required=True)
        if phase == "report":
            local.add_argument("--output", type=Path, required=True)
            local.add_argument("--json-output", type=Path, help="Export the portable checkpoint as JSON")
        else:
            local.add_argument("--tools", type=major_tools, default="lean@1")
            local.add_argument("--version", default="4.36.0")
            if phase == "smoke":
                local.add_argument("--job", help="Collect a previously submitted identical smoke action")
            elif phase == "batch":
                local.add_argument("--retry", action="append", default=[], metavar="PROBLEM")
    args = parser.parse_args()
    if args.phase == "worker":
        worker(args.problem, args.version)
    elif args.phase == "report":
        report(args)
    else:
        return run(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
