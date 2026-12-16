"""Describe generated populations and planned actions without executing judges."""

import argparse
import json
from pathlib import Path

from .worker import ROOT, adapter, digest


def population(problem):
    """Count new and retained cases and reject any change to a retained record."""
    baseline_path = ROOT / "difftest/results" / problem / "results.json"
    baseline = json.loads(baseline_path.read_text())
    module = adapter(problem)
    cases = list(module.generate(baseline["seed"]))
    indexed = {case["id"]: case for case in cases}
    if len(indexed) != len(cases):
        raise ValueError("duplicate case IDs: " + problem)
    retained = {case["id"]: case for case in baseline["cases"]}
    changed = [key for key, case in retained.items() if indexed.get(key) != case]
    if changed:
        raise ValueError("retained cases changed: " + problem + ": " + ", ".join(changed))
    new = [case for case in cases if case["id"] not in retained]
    shards = sorted({case["input_index"] // 16 for case in cases})
    targets = {}
    for case in cases:
        if case.get("control_target"):
            targets.setdefault(case["control_target"], []).append(case["id"])
    return {"problem": problem, "seed": baseline["seed"],
            "baseline_sha256": digest(baseline_path.read_bytes()),
            "population_sha256": digest(json.dumps(cases, sort_keys=True).encode()),
            "existing_cases": len(retained), "new_cases": len(new), "total_cases": len(cases),
            "existing_inputs": len({case["input_index"] for case in baseline["cases"]}),
            "total_inputs": len({case["input_index"] for case in cases}),
            "shards": shards, "judge_actions": 3 * len(shards),
            "smoke_actions": 2, "harness_unit_actions": 1,
            "control_unit_actions": int(bool(targets)),
            "certificate_targets": targets, "new_case_ids": [case["id"] for case in new]}


def manifest(problems):
    """Aggregate exact deterministic counts while keeping each problem independently schedulable."""
    entries = [population(problem) for problem in sorted(set(problems))]
    totals = {key: sum(entry[key] for entry in entries) for key in (
        "existing_cases", "new_cases", "total_cases", "existing_inputs", "total_inputs",
        "judge_actions", "smoke_actions", "harness_unit_actions", "control_unit_actions")}
    totals["problems"] = len(entries)
    totals["shards"] = sum(len(entry["shards"]) for entry in entries)
    totals["actions"] = sum(totals[key] for key in (
        "judge_actions", "smoke_actions", "harness_unit_actions", "control_unit_actions"))
    return {"schema": 1, "scope": "planned actions; no judges executed", "totals": totals,
            "problems": entries}


def main():
    """Write the exact manifest for explicitly selected adapters."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problems", nargs="+")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    output = json.dumps(manifest(args.problems), indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(output)
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
