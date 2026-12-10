# Longest common subsequence differential adapter

The Lean restatement decides the two length bounds and equality with the
original `lcs_spec`. Both equivalences are definitional and audited with
`#print axioms`. The original Lean file is appended unchanged, with the shared
protocol and this restatement. The judge evaluates the original `lcs_spec`.
Inputs are concrete `List Char` values with decimal Unicode scalar values
on the wire.

Seed 180 selects sixteen fixtures and 64 random pairs, with random lengths
from zero through seven to bound the original exponential recursion. Fixtures
include empty lists, repeated and reversed lists, disjoint lists, Unicode
scalar endpoints and values around the surrogate interval, supplementary
characters, and either length bound at 3000 with the other list empty.
An independent dynamic program computes each correct length. Deduplicated
candidates include that length, its natural predecessor and successor, zero,
the shorter input length, one beyond it, and the Usize endpoint and successor.
The equality postcondition has a unique correct result.

The gated population additionally includes inputs of length 3001 in the first
list, the second list, and both lists, each with `expected_pre: false`.
These test each precondition conjunct separately and together. The smoke also
executes a representable precondition rejection at length 3001. Every arm's
precondition requires the two length bounds.

The SPARK declaration is extracted unchanged. A problem-local state package
stores the candidate Usize and the judge-side `Solve` returns it. The original
precondition and postcondition decide acceptance, with the shared exception
attribution distinguishing Pre from Post rejection. The weakened control
retains both input length bounds and only requires that the returned length
is at most the shorter input length. Incorrect lengths within that interval
expose the missing equality.

The native wire encodes each vector as a count of consecutive equal-value runs,
then a scalar and occurrence count for each run. The judge builds each run with
SPARKlib's checked bulk `Append`, preserving element order and multiplicity.

Lean Char and SPARK Scalar both exclude surrogates and range from 0 through
0x10FFFF. Encoding probes put -1, 0xD800, 0xDFFF, 0x110000 and 2^32 into each
SPARK input list separately. Each probe records its raw list in `spark_input`
and a valid U+FFFD reference projection in `input`, which Lean judges. This
explicit encoding layer allows the machine-bound adapter to list raw values
outside the Char/Scalar domain. Surrogate records include the excluded interval
as well as compiler-observed scalar endpoints. SPARK Usize follows Verus's
unsigned 64-bit result; Lean Nat is unbounded. Candidate 2^64 also exercises
the separate machine-bound listing.

Run the committed driver with `--problem longest_common_subsequence --seed 180
--tick 180`, a separate scratch checkpoint, and SPARKlib 16.1.0. Use
`--base 6294269` when generating the report and write it to
`difftest/results/longest_common_subsequence/`.
