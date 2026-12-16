# Merge sort differential testing

Seed: `192`; inputs: **80**; candidate cases: **846**.

Original disagreements: **0**; weakened-control disagreements: **137**;
machine-bound cases: **172**; case errors: **0**.

The complete population passes its gate. All **2532** verdicts for the **844**
retained cases match the baseline, with **0** changes. The two appended cases
retain their existing inputs and select separate positional controls.

| Case | Omitted clause | Lean post | SPARK post | Matching control post |
|---|---|---|---|---|
| merge-certificate-distinctness | Distinct source positions | false | false | true |
| merge-certificate-element-match | Element correspondence | false | false | true |

All three preconditions accept each named probe. Each control retains sortedness,
output and certificate lengths, index bounds and the other positional clause.
Every earlier case retains its broad control and original value-level predicate.

The harness suite discovered 114 tests: 105 passed and nine required separate
environments. Those categories were exercised by the earlier native checks.
The retained smokes and both exception fixtures passed. The original Lean
equivalence audits passed without axioms or inherited admission dependencies.
The original Lean and SPARK specifications are unchanged.

All cases, separate pre/post verdicts, control detections, scalar-bound
exclusions, retained-baseline comparisons and source audits appear in
[results.json](results.json). Finite cases establish these observations.
