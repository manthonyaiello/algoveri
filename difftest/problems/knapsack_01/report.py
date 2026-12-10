"""Render committed-driver evidence with separate control Pre and Post headline counts.

Run as python3 -m difftest.problems.knapsack_01.report with the shared report
arguments, including --state or --results and --output.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys


def control_headline(evidence):
    """Count the compared predicates independently from the driver's case records."""
    counts = Counter()
    for record in evidence["control_disagreements"]:
        lean, control = record["lean"], record["control"]
        if lean["pre"] != control["pre"]:
            counts["pre"] += 1
        elif lean["pre"] and lean["post"] != control["post"]:
            counts["post"] += 1
        else:
            raise ValueError("control record has no predicate disagreement")
    return (f"weakened-control Pre disagreements: **{counts['pre']}**; "
            f"weakened-control Post disagreements: **{counts['post']}**")


def main():
    """Generate the shared evidence and present the control's two predicate counts."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args, _ = parser.parse_known_args()
    result = subprocess.run([sys.executable, "-m", "difftest.harness.run", "report",
                             "--problem", "knapsack_01", *sys.argv[1:]], check=False)
    if result.returncode:
        return result.returncode
    evidence = json.loads((args.output / "results.json").read_text())
    if evidence["problem"] != "knapsack_01":
        raise ValueError("report problem differs")
    total = len(evidence["control_disagreements"])
    combined = f"weakened-control disagreements: **{total}**"
    path = args.output / "results.md"
    markdown = path.read_text()
    if markdown.count(combined) != 1:
        raise ValueError("control headline differs")
    path.write_text(markdown.replace(combined, control_headline(evidence)).rstrip() + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
