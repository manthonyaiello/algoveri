# Original Lean elaboration baseline

`check.py` uses Python's standard library to submit unchanged
`algoveri_data/*/lean_spec.lean` files to grid. It invokes the installed
`lean` directly, using the environment's prebuilt Mathlib modules.

The recorded run is in [results.md](results.md), with the full portable
checkpoint in [results.json](results.json). It preserves every attempt,
including the five initial `List.Sorted` failures and their compatibility
retries. The other 72 original results are reused. No original is edited.

The recorded deviation is [compatibility.lean](compatibility.lean), which
supplies `def List.Sorted := @List.Pairwise` for `bubble_sort`,
`insertion_sort`, `k_smallest`, `merge_sort`, and `quick_sort`, as authorized
on [#155](https://github.com/manthonyaiello/algoveri/issues/155). These are the
five originals whose first checks reported an unknown `List.Sorted`.
The checker inserts the prelude after `import Mathlib`, before the original
declarations in a temporary copy; the original bytes are preserved around
that insertion. Other problems receive no prelude. Each retry records the
original and temporary source hashes and the prelude hash. Diagnostic line
numbers for a temporary copy include the inserted prelude.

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
python3 difftest/lean_baseline/check.py tests --state /tmp/lean-baseline.json
python3 difftest/lean_baseline/check.py report --state /tmp/lean-baseline.json --output difftest/lean_baseline/results.md --json-output difftest/lean_baseline/results.json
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
The checkpoint and report retain all earlier attempts, including failure
diagnostics, and never rerun successful problems. The batch exits nonzero if any problem failed or remains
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
The `tests` command runs the orchestration regression suite as a separate
detached grid action and records its evidence in the checkpoint.
The `report` command regenerates both committed artifact formats offline
from that checkpoint, including summaries, all attempts, smoke timing,
regression evidence and ledger rows. Smoke provenance comes from its
submitting action, with the collecting revision shown separately.

The script logs its own phase, smoke and individual action times of at
least ten seconds through `cost-row -r algoveri`. Collection-only phases use
a size such as `0 actions submitted; 1 collected`. Previously logged rows
are retained without duplication. Ledger failures are recorded and cause a
nonzero exit, while an existing run exception remains the primary error.
