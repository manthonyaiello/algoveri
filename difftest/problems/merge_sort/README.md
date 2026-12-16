# Positional permutation scope

The generator already supplies isolated `certificate-distinctness-only` and
`certificate-element-match-only` cases. Both use non-permutation outputs that
Lean rejects through its original `List.Perm` predicate. Their positional
length, bounds and the other positional conjunct remain true, as checked in
`certificate_checks`. The existing control drops distinctness and element
correspondence together; each isolated case demonstrates the effect of its
single false conjunct.

Index length cannot fail independently while equal output length, bounded
distinct positions and defined correspondence hold: correspondence needs all
output positions and the bounded distinct domain allows no extra positions.
Bounds are also required by source-vector element access preconditions.
An out-of-range source position cannot preserve defined element correspondence.

A malformed positional certificate for an output that already is a permutation
has no rejecting original Lean counterpart. That limitation does not apply to
the existing isolated non-permutation cases. No case or judge behavior changes
as part of this explanation.
