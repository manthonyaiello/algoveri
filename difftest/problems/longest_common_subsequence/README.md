# Longest common subsequence differential adapter

The Lean restatement decides the two length bounds and equality with the
original `lcs_spec`. Both equivalences are definitional and audited with
`#print axioms`. The original Lean file is appended unchanged, with the shared
protocol and this restatement; its placeholder implementation is never called.
No compatibility prelude is needed. Inputs are concrete `List Char` values,
with decimal Unicode scalar values on the wire. There is no generic element
type to specialize.

Seed 180 selects sixteen fixtures and 64 random pairs, with random lengths
from zero through seven to bound the original exponential recursion. Fixtures
include empty lists, repeated and reversed lists, disjoint lists, Unicode
scalar endpoints and values around the surrogate interval, supplementary
characters, and either length bound at 3000 with the other list empty.
An independent dynamic program computes each correct length. Deduplicated
candidates include that length, its natural predecessor and successor, zero,
the shorter input length, one beyond it, and the Usize endpoint and successor.
The equality postcondition has a unique correct result.

`generate(seed, include_pre_misses=True)` additionally produces inputs of
length 3001 in the first list, the second list, and both lists. These test
each precondition conjunct separately and together. The default excludes
them because the current comparator rejects Lean-invalid batch inputs;
enabling them in the gate waits for
[the harness repair](https://github.com/manthonyaiello/algoveri/issues/239).
The smoke still executes a representable precondition rejection at length 3001.

The SPARK declaration is extracted unchanged. A problem-local state package
stores the candidate Usize and the judge-side `Solve` returns it. The original
precondition and postcondition decide acceptance, with the shared exception
attribution distinguishing Pre from Post rejection. The weakened control
retains both input length bounds and only requires that the returned length
is at most the shorter input length. Incorrect lengths within that interval
expose the missing equality.

Lean Char and SPARK Scalar both exclude surrogates and range from 0 through
0x10FFFF. The generator produces valid Unicode scalars. SPARK Usize follows
Verus's unsigned 64-bit result; Lean Nat is unbounded. Candidate 2^64 exercises
the separate machine-bound listing rather than a contract disagreement.

Run the committed driver with `--problem longest_common_subsequence --seed 180
--tick 180`, a separate scratch checkpoint, and SPARKlib 16.1.0. Use
`--base 1d832f7` when generating the report and write it only to
`difftest/results/longest_common_subsequence/`.
