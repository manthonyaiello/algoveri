# Positional permutation coverage

The original value-level Lean comparison remains unchanged. Added cases pair
input `[2,1]` with sorted output `[1,1]`, which Lean rejects as a permutation.
One case points both positions at the input's `1`, isolating distinctness.
Another uses distinct valid positions and isolates element correspondence.
The native original arm executes `Witness_Permutation`; each control retains
all other positional clauses, output length and sortedness. Each target must
be caught independently.

A shorter position sequence cannot retain defined element correspondence for
all output positions. A longer sequence can fail its length equality alone,
but the first input-length positions still form a bounded distinct permutation
and match every output element. Lean therefore accepts that output as a value
permutation. Neither length-only form supplies a rejecting original Lean
comparison while the other original clauses remain true and defined.

Source index bounds are also requirements of the original vector element
accesses. Omitting bounds alone cannot admit a defined out-of-range source
access while retaining element correspondence.

A malformed position certificate for an output that already satisfies
`List.Perm` has no rejecting Lean counterpart. The new cases instead use
non-permutation outputs. Original cases keep their candidate fields, identifiers
and verdict meaning. New scalar/certificate pairs are appended to the population.
