"""Submit and retain one native certificate-control integration unit check."""

import argparse
import io
import json
import os
from pathlib import Path
import re
import shlex
import sys
import time
import unittest

from .run import collect, command, cost, library_payload, provenance, save, sources
from .worker import adapter, digest


def worker(problem):
    """Execute the native control-probe unit test with an explicit adapter selection."""
    os.environ["DIFFTEST_CERTIFICATE_PROBLEM"] = problem
    probes = [case for case in adapter(problem).generate() if case.get("control_target")]
    suite = unittest.defaultTestLoader.loadTestsFromName(
        "difftest.harness.test_certificate_contracts.CertificateContractTests")
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    return {"status": "pass" if result.wasSuccessful() and result.testsRun == 1
            and not result.skipped and probes else "fail", "tests": result.testsRun,
            "skipped": len(result.skipped), "probe_count": len(probes),
            "targets": sorted({case["control_target"] for case in probes}),
            "diagnostics": stream.getvalue()}


def unit_sources(problem):
    """Fingerprint every native control input and its integration driver."""
    inputs = sources(problem, "control")
    for name in ("certificate_units.py", "test_certificate_contracts.py"):
        path = Path(__file__).with_name(name)
        inputs["difftest/harness/" + name] = digest(path.read_bytes())
    return inputs


def run(args):
    """Submit one detached FSF check or collect its retained pending operation."""
    submission = provenance()
    inputs = unit_sources(args.problem)
    state = json.loads(args.state.read_text()) if args.state.exists() else {"attempts": []}
    attempts = state["attempts"]
    if attempts and attempts[-1].get("result", {}).get("status") == "pass" and (
            attempts[-1]["sources"] == inputs):
        print(json.dumps(attempts[-1]["result"]))
        return 0
    if attempts and attempts[-1].get("result", {}).get("status") == "fail" and not args.retry and (
            attempts[-1]["sources"] == inputs):
        print(json.dumps(attempts[-1]["result"]))
        return 1
    if not attempts or attempts[-1].get("result", {}).get("status") not in {None, "uncollected"}:
        payload = library_payload(args.sparklib)
        argv = ["python3", "-m", "difftest.harness.certificate_units", "worker",
                "--problem", args.problem]
        bootstrap = ['sh', '-c', 'set -eu; printf %s "$@" | base64 -d | tar -xz; exec '
                     + shlex.join(argv), 'payload',
                     *[payload[index:index + 60000] for index in range(0, len(payload), 60000)]]
        output = command(["grid", "job", "run", "--tools", "fsf@1", "--up-to", "1",
                          "--timeout", "300", "--detach", "--", *bootstrap])
        match = re.search(r"^job-[a-f0-9-]+$", output.stdout, re.MULTILINE)
        if output.returncode or not match:
            raise RuntimeError("unit submission failed: " + output.stderr.strip())
        attempts.append({"job_id": match.group(), "sources": inputs, "submission": submission})
        save(args.state, state)
    result = collect(attempts[-1]["job_id"])
    attempts[-1]["result"] = result
    cost(result, "certificate unit", result.get("action_wall_seconds"), "1 action; " + args.problem, args.tick)
    save(args.state, state)
    print(json.dumps(result))
    return int(result.get("status") != "pass")


def main():
    """Select a native control-probe check without running any scalar population."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("run", "worker"))
    parser.add_argument("--problem", required=True)
    parser.add_argument("--state", type=Path)
    parser.add_argument("--sparklib", type=Path)
    parser.add_argument("--tick", type=int, default=0)
    parser.add_argument("--retry", action="store_true")
    args = parser.parse_args()
    if args.phase == "worker":
        try:
            result = worker(args.problem)
        except Exception as exc:
            result = {"status": "fail", "cause": str(exc)}
        print(json.dumps(result))
        return int(result["status"] != "pass")
    if not args.state or not args.sparklib:
        parser.error("run requires --state and --sparklib")
    started = time.monotonic()
    result = run(args)
    seconds = round(time.monotonic() - started, 3)
    measured = {}
    cost(measured, "certificate unit orchestration", seconds, "1 orchestration; " + args.problem, args.tick)
    return result


if __name__ == "__main__":
    sys.exit(main())
