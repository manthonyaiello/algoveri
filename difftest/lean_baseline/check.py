#!/usr/bin/env python3
"""Elaborate unchanged original Lean specs through resumable grid actions."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = "difftest/lean_baseline/check.py"
SMOKE = "lean --version && python3 --version && lean algoveri_data/binary_search/lean_spec.lean"
SUCCESS = {"pass", "sorry_only", "warnings"}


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
        started = time.monotonic()
        checked = command(["lean", str(source.relative_to(ROOT))], timeout=90)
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


def collect(job, problem=None):
    """Separate terminal action failures from retryable collection errors."""
    checked = command(["grid", "job", "collect", job])
    record = manifest(job)
    result = {"head_sha": record["sha"], "clean_worktree": not record["dirty"],
              "grid_environment": record["environment"], "grid_revision": record["environment_revision"],
              "toolchain": record.get("toolchain"), "action_wall_seconds": execution_seconds(record),
              "cached_result": record.get("cached_result"), "collection_returncode": checked.returncode}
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
    started, new_actions, collected = time.monotonic(), 0, 0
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
            collected += 1
            if result["status"] not in SUCCESS:
                raise RuntimeError("smoke failed; stop and report: " + result.get("cause", result["status"]))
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
                attempts.append({"job_id": job, "submission": checked})
                new_actions += 1
                save(args.state, state)
            pending = {p: attempts[-1] for p, attempts in state["jobs"].items()
                       if "result" not in attempts[-1] or attempts[-1]["result"]["status"] == "uncollected"}
            with ThreadPoolExecutor(max_workers=8) as pool:
                futures = {pool.submit(collect, attempt["job_id"], p): p for p, attempt in pending.items()}
                for future in as_completed(futures):
                    problem = futures[future]
                    result = future.result()
                    if result.get("source_sha256", hashes[problem]) != hashes[problem]:
                        result.update(status="provenance_error", cause="returned source hash differs")
                    if not result["clean_worktree"]:
                        result.update(status="provenance_error", cause="grid snapshot was dirty")
                    state["jobs"][problem][-1]["result"] = result
                    collected += result["status"] != "uncollected"
                    save(args.state, state)
            counts = Counter(attempts[-1].get("result", {}).get("status", "uncollected")
                             for attempts in state["jobs"].values())
            print(json.dumps({"population": len(hashes), "results": dict(counts)}))
            if any(status not in SUCCESS for status in counts):
                return 1
        return 0
    finally:
        elapsed = round(time.monotonic() - started, 3)
        step.update(wall_seconds=elapsed, new_actions=new_actions, newly_collected=collected)
        if elapsed >= 10:
            logged = command(["cost-row", "-r", "algoveri", "lean-baseline-" + args.phase,
                              f"{new_actions} submitted {collected} collected", str(elapsed)])
            step["cost_logged"] = logged.returncode == 0
            if logged.returncode:
                step["cost_error"] = logged.stderr.strip()
        state["steps"].append(step)
        save(args.state, state)
        if step.get("cost_logged") is False:
            raise RuntimeError("cost-row failed: " + step["cost_error"])


def report(args):
    """Render each result with its actual snapshot, cleanliness, diagnostics and time."""
    state = json.loads(args.state.read_text())
    resolutions = sorted({(attempt["result"]["grid_environment"], str(attempt["result"]["grid_revision"]))
                          for attempts in state["jobs"].values() for attempt in attempts
                          if "grid_revision" in attempt.get("result", {})})
    lines = ["# Original Lean elaboration baseline", "",
             f"Grid environment selector: `{state['tools']}`; Lean/Mathlib: `v{state['version']}`.",
             "Recorded environment resolutions: " + ", ".join(
                 f"`{name}` revision `{revision}`" for name, revision in resolutions) + ".",
             "One unpinned action per unchanged original, 1 vCPU, 120 s action limit; Lean limit 90 s.",
             "Wall seconds measure Lean elaboration, or the action when the worker cannot return a measurement.",
             "Action seconds include worker startup and version checks.",
             "`sorry_only` means only sorry warnings; `warnings` means successful elaboration with other diagnostics.",
             "Heads and cleanliness below come from each action's grid manifest, not the report revision.", "",
             "| Problem | Result | Wall seconds | Action seconds | Head | Clean |",
             "|---|---|---:|---:|---|---|"]
    details = []
    counts = Counter()
    for problem in state["sources"]:
        attempts = state["jobs"].get(problem, [])
        result = attempts[-1].get("result", {}) if attempts else {}
        status = result.get("status", "uncollected")
        counts[status] += 1
        lines.append(f"| {problem} | {status} | {result.get('wall_seconds', '—')} | "
                     f"{result.get('action_wall_seconds', '—')} | {result.get('head_sha', '—')} | "
                     f"{result.get('clean_worktree', '—')} |")
        if status not in {"pass", "sorry_only"}:
            details.extend(["", f"## {problem}", "", "```text",
                            (result.get("cause", "") + "\n" + result.get("stdout", "")
                             + result.get("stderr", "")).strip() or "No result collected.", "```"])
    lines.extend(["", "Counts: " + ", ".join(f"{name}={count}" for name, count in sorted(counts.items())),
                  "", "## Run wall times", ""])
    for step in state["steps"]:
        lines.append(f"- {step['phase']}: {step['wall_seconds']} s; head `{step['head_sha']}`; "
                     f"clean `{step['clean_worktree']}`; submitted {step['new_actions']}; "
                     f"collected {step['newly_collected']}; cost logged: "
                     f"{step.get('cost_logged', 'under ten seconds')}.")
    args.output.write_text("\n".join(lines + details) + "\n")


def main():
    """Parse local orchestration, reporting and the remote worker entry point."""
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="phase", required=True)
    remote = sub.add_parser("worker")
    remote.add_argument("problem")
    remote.add_argument("--version", default="4.36.0")
    for phase in ("smoke", "batch", "report"):
        local = sub.add_parser(phase)
        local.add_argument("--state", type=Path, required=True)
        if phase == "report":
            local.add_argument("--output", type=Path, required=True)
        else:
            local.add_argument("--tools", type=major_tools, default="lean@1")
            local.add_argument("--version", default="4.36.0")
            if phase == "smoke":
                local.add_argument("--job", help="Collect a previously submitted identical smoke action")
            else:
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
