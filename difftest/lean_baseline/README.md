# Original Lean elaboration baseline

`check.py` uses Python's standard library to submit unchanged
`algoveri_data/*/lean_spec.lean` files to grid. It invokes the installed
`lean` directly, using the environment's prebuilt Mathlib modules.

Run from a clean checkout with Python 3, grid, and `cost-row` on PATH.
Keep the checkpoint outside the checkout so it does not enter snapshots:

```sh
python3 difftest/lean_baseline/check.py smoke --state /tmp/lean-baseline.json
python3 difftest/lean_baseline/check.py batch --state /tmp/lean-baseline.json
python3 difftest/lean_baseline/check.py report --state /tmp/lean-baseline.json --output difftest/lean_baseline/results.md
```

The smoke checks `lean --version`, environment metadata, and the original
`binary_search` spec in one action with a 120 second limit. The batch reuses
that result, submits one detached action per remaining problem at 1 vCPU,
and collects independently. No node is pinned. A failed smoke blocks the
batch; individual elaboration failures remain separate results. Inspect
environment errors before continuing. The driver never fetches or builds
Mathlib.

Repeat a command with the same checkpoint to collect outstanding jobs.
Completed results survive interruption and are reused when the source
hashes and toolchain agree, including after reporting-only changes.
A terminal failed action remains recorded; retry a failed collection by
repeating the command. Use a separate checkpoint for a new toolchain:
`--tools` selects the grid environment and `--version` selects the expected
Lean/Mathlib version. These options must identify an installed environment.

The checkpoint retains full diagnostics, job IDs, source SHA-256 hashes,
submission heads, and worker elaboration times. The report distinguishes
exit-zero results with only `sorry` warnings from every other diagnostic.
Run wall times include submission and collection; runs of at least ten
seconds are logged through `cost-row -r algoveri`.
