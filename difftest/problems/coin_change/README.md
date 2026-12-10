# Coin change

The Lean judge enumerates fixed-length integer count vectors with entries in
`0..amount`. The proof bounds each nonnegative count by the weighted sum when
every denomination is positive, then proves that restricting both quantifiers
to this enumeration preserves the unchanged original contract, including the
`result = -1` branch. The original implementation and correctness theorem are
never called. No compatibility prelude is needed.

SPARK expresses the postcondition through `Witness_Counts` and
`Lemma_Lower_Bound`. The adapter returns the candidate from `Min_Coins`,
enumerates the same complete count population, calls the original lemma for
every valid vector, and supplies a matching exact-count vector to the original
witness contract. If none exists, that witness contract rejects the candidate.
The weakened control drops optimality from the lemma while retaining
impossibility and the original attainment contract. These are contract-judge
bodies, rather than witness implementations.

Seed 177 generates 80 Lean-valid inputs. Random problems have at most three
coin types and amount eight; fixtures also cover duplicate denominations,
order changes, impossible amounts, zero amount, length 100, and denomination
and amount 10000. Large-length fixtures have amount zero, and amount-10000
fixtures have one coin type, keeping the exhaustive population small. The
independent candidate oracle uses dynamic programming. Negative, unattained,
nonminimal, false-impossibility, I64 endpoint and out-of-I64 outputs exercise
the postcondition and representation limits. The minimum coin count is unique.

`generate(seed=177, include_near_misses=True)` additionally enables empty and
length-101 lists, amount 10001, coin zero, coin 10001, and values one above
U64's range. This switch defaults to false: population precondition rejections
wait for the shared comparator update in #239. The rejection smoke remains
enabled. Default results therefore do not establish population agreement on
Lean-invalid inputs.

Lean `Nat` denominations and amounts map to U64; the Lean `Int` result maps to
I64, following Verus. The Lean precondition already confines its valid scalar
inputs to 10000, so default machine-bound exclusions occur in candidate outputs.
The adapter lists those exclusions separately using compiler-observed ranges.

Run the shared driver with `--problem coin_change --seed 177 --tick 177` and
report against BASE `1d832f7`. Results belong in `difftest/results/coin_change/`.
