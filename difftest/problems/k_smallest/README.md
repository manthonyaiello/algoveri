# Selection differential-test scope

Scalar cases compare the original Lean existential postcondition with the
original SPARK contracts. Lean searches every input permutation. SPARK receives
the unchanged input as output Data, an identity output permutation, and a stable
sorted input with its source-index permutation. These cases keep their existing
identifiers, candidates and verdict meaning.

Supplied-certificate cases instantiate the body of Lean's original existential
with the case's sorted list. `certificate_equiv` identifies this body directly.
The SPARK judge executes `Witness_Sorted` and `Witness_Sorted_Permutation` on
that supplied list. Each case records the four Lean conjunct decisions in
`certificate_checks`. This mode has its own verdict: rejecting its supplied
certificate says nothing about whether some other certificate proves the scalar.

| Conjunct | Isolated rejecting certificate | Control |
|---|---|---|
| Sorted list has input length | Impossible while permutation holds, since `List.Perm` implies equal lengths | Redundant with permutation |
| Sorted list is ordered | Input `[2,1]`, list `[2,1]`, index `0`, value `2` | Drop ordering |
| Selected value equals the list value at the index | Input `[2,1]`, list `[1,2]`, index `0`, value `2` | Drop selected-value equality |
| Sorted list permutes the input | Input `[2,1]`, list `[1,1]`, index `0`, value `1` | Drop permutation |

The three controls retain every other conjunct. The shared gate requires a
Lean rejection, an original SPARK rejection and a weakened SPARK acceptance for
each `control_target`. A detection for one target cannot satisfy another.

The source-index sequence encodes SPARK's permutation proof. Its length, bounds,
distinctness and element correspondence have no separate counterpart in Lean's
original predicate, which mentions only `List.Perm` on values. In particular,
duplicate values may admit several correct positional certificates. This mode
tests the value-permutation conjunct through a valid positional certificate or
one with a mismatching value. It does not claim isolated coverage of each
positional proof clause. Likewise, output Data and its preservation certificate
are absent from the original scalar Lean output. They remain the unchanged
input and identity permutation.

Index-precondition cases include empty input, index equal to length, index equal
to length plus one, `Usize'Last`, and a value above `Usize'Last`. The final case
is a representation exclusion. All generated selection inputs have at most five
elements, keeping the permutation search finite and small.
