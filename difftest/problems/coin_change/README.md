# Coin change

The Lean judge enumerates fixed-length integer count vectors with entries in
`0..amount`. The proof bounds each nonnegative count by the weighted sum when
every denomination is positive, then proves that restricting both quantifiers
to this enumeration preserves the unchanged original contract, including the
`result = -1` branch. The judge evaluates these finite predicates alongside
the original contract definitions.

SPARK expresses the postcondition through `Witness_Counts` and
`Lemma_Lower_Bound`. The adapter returns the candidate from `Min_Coins`,
enumerates the same complete count population, calls the original lemma for
every valid vector, and supplies a matching exact-count vector to the original
witness contract. If none exists, that witness contract rejects the candidate.
The weakened control drops optimality from the lemma while retaining
impossibility and the original attainment contract.

Seed 177 generates 80 Lean-valid inputs and seven Lean-rejected inputs.
Random problems have at most three
coin types and amount eight; fixtures also cover duplicate denominations,
order changes, impossible amounts, zero amount, length 100, and denomination
and amount 10000. Large-length fixtures have amount zero, and amount-10000
fixtures have one coin type, keeping the exhaustive population small. The
independent candidate oracle uses dynamic programming. Negative, unattained,
nonminimal, false-impossibility, I64 endpoint and out-of-I64 outputs exercise
the postcondition and representation limits. The minimum coin count is unique.

The default `generate(seed=177, include_near_misses=True)` includes empty and
length-101 lists, amount 10001, coin zero, coin 10001, and values one above
U64's range. These inputs carry `expected_pre: false`; the driver records
Lean-rejected counts and compares precondition decisions in both directions.
The smoke also exercises a coin-zero precondition rejection. Every judge arm
has the positive-denomination and length/amount restrictions.

Lean `Nat` denominations and amounts map to U64; the Lean `Int` result maps to
I64, following Verus. Machine-bound cases include candidate outputs and the
two out-of-U64 input near-misses. The adapter lists exclusions separately using
compiler-observed ranges.

Run the shared driver with `--problem coin_change --seed 177 --tick 177` and
report against BASE `6294269`. Results belong in `difftest/results/coin_change/`.


## Supplied certificates

Scalar cases retain their existing existential and universal comparisons.
Supplied-count cases compare the instantiated original `is_valid_change` and
attainment predicates, or the instantiated lower-bound lemma. The original arm
executes `Witness_Counts` or `Lemma_Lower_Bound` on those counts. Independent
controls omit nonnegativity, amount equality, attainment, feasibility or the
count lower bound, retaining every other conjunct. These cases also exercise
the validity predicate that restricts the lemma's quantified domain.

The empty wrong-length certificate is a diagnostic rejection. Equal count and
coin lengths are also required by the retained `Total_Amount` precondition;
omitting only the outer length conjunct cannot make that certificate accepted
while this helper precondition remains. Its control is therefore dependent.
The negative-count probe uses `[-2,2]` for denominations `[1,2]`, amount `2`,
and candidate `0`, so amount and attainment still hold. No scalar case or
original specification changes. `certificate_equiv` is separately audited.
