# Positional permutation coverage

The original value-level Lean comparison remains unchanged. Added cases pair
input `[2,1]` with sorted output `[1,1]`, which Lean rejects as a permutation.
One case points both positions at the input's `1`, isolating distinctness.
Another uses distinct valid positions and isolates element correspondence.
The native original arm executes `Witness_Permutation`; each control retains
all other positional clauses, output length and sortedness. Each target must
be caught independently.

Certificate length cannot fail alone while every output correspondence is
defined and retained: equal output length requires all original positions,
and bounded distinct positions cannot contain additional entries. For the
one-based range checks, all element accesses must also retain valid vector
indices. Dropping bounds alone cannot yield a defined mismatching access.
These are dependencies on retained clauses and access preconditions.

A malformed position certificate for an output that already satisfies
`List.Perm` has no rejecting Lean counterpart. The new cases instead use
non-permutation outputs. Original cases keep their candidate fields, identifiers
and verdict meaning. New scalar/certificate pairs are appended to the population.
