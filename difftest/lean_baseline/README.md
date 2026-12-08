# Original Lean elaboration baseline

`check.py` uses Python's standard library to submit unchanged
`algoveri_data/*/lean_spec.lean` files to grid. It invokes the installed
`lean` directly, using the environment's prebuilt Mathlib modules.

The recorded run is in [results.md](results.md), with the full portable
checkpoint in [results.json](results.json). It collected all 77 originals:
37 with only `sorry` warnings, 35 with additional warnings, and five with
`List.Sorted` elaboration errors. No original was edited.

The local driver needs Python 3 (standard library only), grid, and
`cost-row` on PATH. This repository has no `pyproject.toml` and is not
uv-managed. Select a Python interpreter that can execute git successfully.
Run from a clean checkout. The default environment selector is `lean@1`;
pin only the major version. The recorded run used environment `lean`
revision `1.0.0`, with Lean `4.36.0` and Mathlib `v4.36.0`.
Keep the checkpoint outside the checkout so it does not enter snapshots:

```sh
python3 difftest/lean_baseline/check.py smoke --state /tmp/lean-baseline.json
python3 difftest/lean_baseline/check.py batch --state /tmp/lean-baseline.json
python3 difftest/lean_baseline/check.py report --state /tmp/lean-baseline.json --output difftest/lean_baseline/results.md
```

The smoke checks `lean --version`, `python3 --version`, and the original
`binary_search` spec in one action with a 120 second limit. To collect an
already submitted identical smoke, add `--job JOB_ID` to the smoke command.
The batch submits one detached action per original problem at 1 vCPU,
and collects independently. No node is pinned. A failed smoke blocks the
batch; individual elaboration failures remain separate results. Inspect
environment errors before continuing. The driver never fetches or builds
Mathlib.

Repeat a command with the same checkpoint to collect outstanding jobs.
Completed results survive interruption and are reused when the source
hashes and toolchain agree, including after reporting-only changes.
A transient collection error is marked `uncollected`; repeating the command
re-collects that same job. A terminal timeout, crash, action error or
elaboration error has its own status and cause. To resubmit only a terminal
failed problem, add `--retry PROBLEM` to the batch command (repeatable).
The checkpoint retains all earlier attempts and never reruns successful
problems. The batch exits nonzero if any problem failed or remains
uncollected, and prints counts by status.

Use a separate checkpoint for a new toolchain:
`--tools lean@1` selects the latest available environment revision in major
version 1; `--version` selects the expected
Lean/Mathlib version. These options must identify an installed environment.

The checkpoint retains full diagnostics, job IDs, source SHA-256 hashes,
submission heads, and worker elaboration times. The report distinguishes
exit-zero results with only `sorry` warnings from every other diagnostic.
Both the checked submission revision and the actual snapshot revision and
cleanliness from grid's manifest are recorded per attempt. Reports show the
actual revision of each result even when collecting results at a later head.
Failed git checks abort submission rather than asserting cleanliness.
`sorry_only` accepts Lean's backtick or apostrophe quoting; additional
warnings are retained as successful elaboration with diagnostics.
Run wall times include submission and collection; runs of at least ten
seconds are logged through `cost-row -r algoveri`, including collection-only
runs with zero new submissions.
