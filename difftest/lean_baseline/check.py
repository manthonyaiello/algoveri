#!/usr/bin/env python3
"""Elaborate unchanged original Lean specs through resumable grid actions."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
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


def command(argv):
    """Capture a command without a shell."""
    return subprocess.run(argv, cwd=ROOT, text=True, capture_output=True)


def worker(problem, version):
    """Measure one original spec using only the installed Lean environment."""
    source = ROOT / "algoveri_data" / problem / "lean_spec.lean"
    result = {"problem": problem, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
    started = time.monotonic()
    try:
        lean = command(["lean", "--version"])
        result["lean_version"] = lean.stdout.strip()
        result["mathlib_version"] = os.environ.get("GRID_MATHLIB_VERSION")
        mathlib = os.environ.get("GRID_MATHLIB_ROOT")
        if (lean.returncode or not re.search(rf"\bversion {re.escape(version)}\b", lean.stdout)
                or result["mathlib_version"] != "v" + version
                or not mathlib or not Path(mathlib).is_dir() or not os.environ.get("LEAN_PATH")):
            raise RuntimeError("installed Lean/Mathlib environment does not match the requested version")
        started = time.monotonic()
        checked = command(["lean", str(source.relative_to(ROOT))])
        result.update(returncode=checked.returncode, stdout=checked.stdout, stderr=checked.stderr)
        if re.search(r"unknown module prefix|object file .* does not exist|failed to open.*Mathlib",
                     checked.stdout + checked.stderr, re.IGNORECASE):
            result["environment_error"] = "Mathlib modules are unavailable"
    except (OSError, RuntimeError) as exc:
        result["environment_error"] = str(exc)
    result["wall_seconds"] = round(time.monotonic() - started, 3)
    print(json.dumps(result))


def save(path, state):
    """Atomically checkpoint submitted jobs and collected results."""
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(state, indent=2) + "\n")
    temporary.replace(path)


def collect(problem, job):
    """Collect one independently submitted action, preserving transport failures."""
    checked = command(["grid", "job", "collect", job])
    try:
        result = json.loads(checked.stdout)
        if result.get("problem") != problem:
            raise ValueError("returned problem differs from submitted problem")
    except (ValueError, TypeError):
        return {"collection_error": checked.stderr.strip() or checked.stdout.strip(),
                "collection_returncode": checked.returncode}
    result["collection_returncode"] = checked.returncode
    return result


def run(args):
    """Submit a smoke or the remaining population, then checkpoint each collection."""
    status = command(["git", "status", "--porcelain"])
    status.check_returncode()
    if status.stdout:
        raise RuntimeError("commit changes before submitting a clean gate")
    revision = command(["git", "rev-parse", "HEAD"])
    revision.check_returncode()
    head = revision.stdout.strip()
    sources = sorted((ROOT / "algoveri_data").glob("*/lean_spec.lean"))
    hashes = {p.parent.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    if args.state.exists():
        state = json.loads(args.state.read_text())
        if (state["sources"] != hashes or state["tools"] != args.tools
                or state["version"] != args.version):
            raise RuntimeError("state belongs to different sources or toolchain; use a new state file")
    else:
        state = {"head_sha": head, "clean_worktree": True, "tools": args.tools,
                 "version": args.version, "sources": hashes, "jobs": {}, "steps": []}
    if args.phase == "batch":
        smoke = state["jobs"].get("binary_search", {}).get("result", {})
        if smoke.get("environment_error") or smoke.get("returncode") != 0:
            raise RuntimeError("a successful bounded smoke is required before the batch")
    population = ["binary_search"] if args.phase == "smoke" else sorted(hashes)
    started = time.monotonic()
    save(args.state, state)
    try:
        for problem in population:
            if problem in state["jobs"]:
                continue
            submitted = command(["grid", "job", "run", "--tools", args.tools, "--up-to", "1",
                                 "--timeout", "120", "--detach", "--", "python3", SCRIPT,
                                 "worker", problem, "--version", args.version])
            match = re.search(r"^job-[a-f0-9-]+$", submitted.stdout, re.MULTILINE)
            if submitted.returncode or not match:
                raise RuntimeError("submission failed; existing jobs retained: " + submitted.stderr.strip())
            state["jobs"][problem] = {"job_id": match.group(), "submission_head_sha": head}
            save(args.state, state)
        pending = {p: state["jobs"][p] for p in population
                   if "result" not in state["jobs"][p]
                   or "collection_error" in state["jobs"][p]["result"]}
        with ThreadPoolExecutor(max_workers=8) as pool:
            futures = {pool.submit(collect, p, j["job_id"]): p for p, j in pending.items()}
            for future in as_completed(futures):
                problem = futures[future]
                result = future.result()
                if result.get("source_sha256", hashes[problem]) != hashes[problem]:
                    raise RuntimeError("returned source hash differs: " + problem)
                state["jobs"][problem]["result"] = result
                save(args.state, state)
        failures = [p for p in population if state["jobs"][p]["result"].get("environment_error")]
        if failures:
            raise RuntimeError("environment failure; stop and report: " + ", ".join(failures))
    finally:
        elapsed = round(time.monotonic() - started, 3)
        step = {"phase": args.phase, "head_sha": head, "clean_worktree": True,
                "wall_seconds": elapsed, "new_actions": len(pending) if "pending" in locals() else 0}
        if elapsed >= 10:
            logged = command(["cost-row", "-r", "algoveri", "lean-baseline-" + args.phase,
                              str(step["new_actions"]), str(elapsed)])
            step["cost_logged"] = logged.returncode == 0
            if logged.returncode:
                print(logged.stderr, file=sys.stderr)
        state["steps"].append(step)
        save(args.state, state)
    print(f"Collected {len(population)} original specs; state: {args.state}")


def report(args):
    """Render portable results, including every diagnostic and each measured time."""
    state = json.loads(args.state.read_text())
    lines = ["# Original Lean elaboration baseline", "",
             f"Head checked: `{state['head_sha']}`; clean worktree: `{state['clean_worktree']}`.",
             f"Grid tools: `{state['tools']}`; Lean and Mathlib: `v{state['version']}`.",
             "One unpinned action per original, 1 vCPU, 120 s action limit. Sources are unchanged.",
             "Times measure the Lean elaboration subprocess on the worker, excluding queue and collection.",
             "`pass` means exit zero with only `sorry` warnings; other diagnostics are retained below.", "",
             "| Problem | Result | Wall seconds |", "|---|---|---:|"]
    details = []
    for problem in sorted(state["sources"]):
        result = state["jobs"].get(problem, {}).get("result", {})
        diagnostics = result.get("stdout", "") + result.get("stderr", "")
        messages = [line for line in diagnostics.splitlines() if line.strip()]
        only_sorry = all(re.search(r"warning: declaration uses 'sorry'$", line) for line in messages)
        status = "pass" if result.get("returncode") == 0 and only_sorry else "diagnostics"
        if not result or result.get("collection_error"):
            status = "not collected"
        lines.append(f"| {problem} | {status} | {result.get('wall_seconds', '—')} |")
        if status != "pass":
            details.extend(["", f"## {problem}", "", "```text",
                            diagnostics.rstrip() or json.dumps(result, sort_keys=True), "```"])
    lines.extend(["", "## Run wall times", ""])
    for step in state["steps"]:
        lines.append(f"- {step['phase']}: {step['wall_seconds']} s; cost ledger logged: "
                     f"{step.get('cost_logged', 'under ten seconds')}.")
    args.output.write_text("\n".join(lines + details) + "\n")


def main():
    """Parse the local orchestration and remote worker commands."""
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
            local.add_argument("--tools", default="fsf@1.2.0")
            local.add_argument("--version", default="4.36.0")
    args = parser.parse_args()
    if args.phase == "worker":
        worker(args.problem, args.version)
    elif args.phase == "report":
        report(args)
    else:
        run(args)


if __name__ == "__main__":
    main()
