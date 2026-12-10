# Tree zig-zig differential test

The adapter decides strict tree ordering, value-set equality and promotion of
the input's left-left grandchild. Its equivalence proofs keep the original
root expression, including `get!`. Stored Lean integers map to SPARK U64;
each out-of-range input or candidate node is listed separately.

Seed 211 selects 80 valid inputs and ten precondition near-misses. The
near-misses cover an absent root, left child or left-left grandchild; left
and right ordering; equal keys on each side; deeper left and right ordering;
and a node that violates an ancestor bound. They have `expected_pre: false`.
All three arms have non-total preconditions. Ninety input indices form six
shards of at most sixteen inputs per arm: eighteen judge actions plus the
shared unit-test action, each at one vCPU with a 300-second deadline.

Candidate outputs include several valid shapes, the unchanged input with the
wrong root, missing and extra values, reordered children, a duplicate key,
empty output and machine-bound values. The duplicate candidate preserves
the promoted root and the exact value set while breaking strict ordering.
The control keeps all contract clauses except the promoted-root equality.

Use an external checkpoint and the SPARKlib 16.1.0 release directory:

```sh
python3 -m difftest.harness.run smoke --problem bst_zigzig --seed 211 --tick 211 --state "$state" --sparklib "$sparklib_release" --retry smoke-lean --retry smoke-spark
python3 -m difftest.harness.run batch --problem bst_zigzig --seed 211 --tick 211 --state "$state" --sparklib "$sparklib_release"
python3 -m difftest.harness.run report --problem bst_zigzig --seed 211 --tick 211 --state "$state" --base 845e349 --output difftest/results/bst_zigzig
```

The driver submits detached actions and collects them on free nodes with
unpinned placement. The portable report records separate precondition and
postcondition decisions, bound exclusions and each control disagreement.

Problem tests check generation, coverage, strictness, wire encoding and native
Pre attribution for null spines. Run them in an FSF grid snapshot carrying
SPARKlib at `sparklib/`:

```sh
python3 -m unittest discover -s difftest/problems/bst_zigzig -p 'test_*.py' -v
```
