# Original Lean elaboration baseline: blocked before submission

Requested environment: `fsf@1.2.0`, Lean `v4.36.0`, Mathlib `v4.36.0`.
Population: the 77 unchanged `algoveri_data/*/lean_spec.lean` originals.
Source BASE: `70c483087acda77086e2d220b3cf746ab7914ca0`.
Driver head: `012985d8c614631658e7aa4438f3fc0e0c90df70`.
A shell `git status --short` check confirmed a clean worktree at that head.
The driver's own git checks failed and did not establish its provenance.

No grid action was submitted. All 77 originals remain **NOT VERIFIED**;
there are no per-problem elaboration results or worker wall times.
The SPARK gate is skipped because no SPARK problem changed.

The driver's smoke invocation failed locally before submission:

```text
git rev-parse --show-toplevel: xcrun: error: unable to load libxcrun
missing compatible architecture (have 'arm64,arm64e', need 'x86_64')
```

The same bounded action submitted directly from the shell reached grid's
environment selection and failed before submission:

```sh
grid job run --tools fsf@1.2.0 --up-to 1 --timeout 120 --detach -- python3 difftest/lean_baseline/check.py worker binary_search --version 4.36.0
```

```text
ERROR: job not submitted: unavailable environment version spark-fsf@1.2.0; available: lean@1.0.0, spark-27.0@3, spark-27.0@1.1.0, spark-fsf@5, spark-fsf@1.1.0
```

The live inventory differs from the requested environment. No alternate
environment or Lean version was selected, and Mathlib was neither fetched
nor built. Lean `v4.25.0` was not assessed: no original reached elaboration,
so the fallback condition has not been met.

The driver attempt measured 0.224 seconds internally; the direct grid
submission tool call completed in under one second. Neither reached the
ten-second cost logging threshold, so neither has a cost ledger row.

Resume only after the environment discrepancy is resolved. The local
driver invocation also needs a bounded recheck of its subprocess execution;
the direct shell submission did not encounter that architecture error.
