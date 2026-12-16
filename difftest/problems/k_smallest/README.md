# Selection differential-test scope

Scalar cases compare the original Lean existential postcondition with the
original SPARK contracts. Lean searches every input permutation. SPARK receives
the unchanged input as output Data, an identity output permutation, and a stable
sorted input with its source-index permutation. These cases keep their existing
identifiers, candidates and verdict meaning.

Supplied-certificate cases instantiate the body of Lean's original existential
with the case's sorted list. `certificate_equiv` identifies this body directly.
The SPARK judge executes `Witness_Sorted` and `Witness_Sorted_Permutation` on
that supplied list. The four initial supplied-list probes record Lean's length,
ordering, selected-value and value-permutation decisions in `certificate_checks`.
The two additional positional probes instead record length, ordering,
selected-value, index length, index bounds, distinctness and element correspondence.
This mode has its own verdict: rejecting its supplied
certificate says nothing about whether some other certificate proves the scalar.

| Conjunct | Isolated rejecting certificate | Control |
|---|---|---|
| Sorted list has input length | Impossible while permutation holds, since `List.Perm` implies equal lengths | Redundant with permutation |
| Sorted list is ordered | Input `[2,1]`, list `[2,1]`, index `0`, value `2` | Drop ordering |
| Selected value equals the list value at the index | Input `[2,1]`, list `[1,2]`, index `0`, value `2` | Drop selected-value equality |
| Sorted list permutes the input | Input `[2,1]`, list `[1,1]`, positions `[1,0]`, index `0`, value `1` | Drop the complete positional permutation predicate |
| Source indices are distinct | Input `[2,1]`, list `[1,1]`, positions `[1,1]`, index `0`, value `1` | Drop distinctness |
| Source indices pair equal values | Input `[2,1]`, list `[1,1]`, positions `[1,0]`, index `0`, value `1` | Drop element correspondence |

Ordering, selected-value, distinctness and element-correspondence controls
retain every other native check. The `k_smallest.permutation` control omits the
entire `Weak_Permutation` call, including index length, bounds, distinctness and
element correspondence. It retains the outer sorted-list length, ordering and
selected-value checks. Its probe falsifies only value permutation among the
four recorded Lean conjuncts; the supplied positions also fail native element
correspondence. This control therefore tests the permutation obligation as a
group, rather than one positional leaf.

SPARK encodes value permutation through those positional leaves and has no
additional value-permutation clause to omit while keeping its complete encoding.
Retaining bounded distinct positions with defined complete correspondence would
still force value permutation. The two positional controls above separately
test the leaves that can fail alone against a rejecting Lean value predicate.

The shared gate requires a
Lean rejection, an original SPARK rejection and a weakened SPARK acceptance for
each `control_target`. A detection for one target cannot satisfy another.

The source-index sequence encodes SPARK's value-permutation claim. Distinctness
and element correspondence each receive an isolated failure for a list that
also fails Lean's `List.Perm`. A bad position sequence for a list that already
is a permutation has no rejecting Lean counterpart, since several position
sequences may map equal values.

Index-certificate length follows from retained clauses when correspondence is
defined: equal sorted-list length requires all source positions, while bounded
distinct positions cannot add further entries. Index bounds are also required
by the original source-element access preconditions. Dropping bounds alone
cannot produce a defined out-of-range source access. These dependencies prevent
isolated length/bounds controls while retaining the other original checks.

Output Data and its preservation certificate are absent from the original
scalar Lean output. A non-permutation Data with a correct scalar still satisfies
Lean's original postcondition; this differs from a supplied sorted list, whose
permutation is an explicit conjunct of the instantiated existential body.
Output Data therefore remains the unchanged input with identity positions.

Index-precondition cases include empty input, index equal to length, index equal
to length plus one, `Usize'Last`, and a value above `Usize'Last`. The final case
is a representation exclusion. All generated selection inputs have at most five
elements, keeping the permutation search finite and small.
