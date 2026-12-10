# Rod-cutting differential testing

The default seed is 176. The population contains eighty Lean-valid inputs with
rod lengths zero through eight, plus five precondition near-misses. The latter
probe each precondition conjunct independently and include an excessive price
at an index beyond the rod length, including a zero-length rod.

The Lean restatement enumerates positive ordered compositions, filters them
using the original validity predicate, and checks upper bounds and attainment.
The equivalence proof shows that every original valid strategy occurs in the
enumeration. Candidate revenues have a unique correct value; wrong candidates
distinguish attainable but suboptimal revenues from unattainable revenues.

The SPARK judge returns the candidate revenue and executes the original ghost
contracts. Its attainment witness is selected by equality with the candidate
from the finite compositions. The upper-bound lemma is tested only on these
positive compositions. A weakened `Is_Valid_Strategy` admitting additional
strategies is not detected by this enumeration. The seeded control retains
attainment and omits the upper-bound checks, exposing attainable but suboptimal
revenues.

Run from the repository root, setting `rod_state` to a checkpoint path outside
the checkout and `sparklib_release` to the SPARKlib 16.1.0 release directory:

```sh
python3 -m difftest.harness.run smoke --problem rod_cutting --seed 176 --tick 176 --state "$rod_state" --sparklib "$sparklib_release"
python3 -m difftest.harness.run batch --problem rod_cutting --seed 176 --tick 176 --state "$rod_state" --sparklib "$sparklib_release"
python3 -m difftest.harness.run report --problem rod_cutting --seed 176 --tick 176 --state "$rod_state" --base bbba56e --output difftest/results/rod_cutting
```

The problem-local adapter tests are in `test_generator.py`; the shared harness
has its own unit suite. Preconditions are compared for every case, with five
Lean-rejected inputs counted separately from machine-bound exclusions.
