# Selection differential-test scope

The compared candidate is the original Lean output, an `Int`. Its postcondition
asserts the existence of a sorted permutation of the input whose value at the
requested index equals that integer. The finite restatement searches all input
permutations and proves equivalence to that entire existential proposition.
The search has no logical size cutoff; the generator uses at most five elements
to bound factorial execution time.

SPARK additionally returns `Data` and exposes separate sorted and permutation
witness functions. The adapter chooses unchanged input data, its identity
permutation, and a stable sorted input with its source-index permutation. The
original arm executes all four functions' contracts with those certificates.

| Clause | Lean decision | SPARK cases | Negative coverage across both arms |
|---|---|---|---|
| Input index is smaller than input length | Original inequality | Original `Pre` | Yes: valid indices, index equal to length, empty input |
| Selected value equals the sorted value at the index | Existential witness's `getD` equality | `Witness_Sorted` equality | Yes: correct values, numeric neighbors, adjacent ranks |
| Sorted witness has input length | Explicit equality, also implied by enumeration membership | Original sorted-witness length clause | No independent wrong-length certificate |
| Sorted witness is ordered | Pairwise order checked for enumerated permutations | `Is_Sorted` on the canonical sorted witness | No bad supplied certificate in SPARK |
| Sorted witness preserves input values | Enumeration membership is equivalent to `List.Perm` | `Is_Permutation` on the canonical sorted certificate | No bad supplied certificate |
| Index certificate has correct length, in-range entries and distinct entries | No index certificate in the original Lean output | `Is_Valid_Index_Permutation` within `Is_Permutation` | No bad supplied certificate |
| Output data has input length and preserves its values | No output data in the original Lean output | Original data-length and output-permutation contracts on unchanged input | No bad supplied output data |

Rejecting an individual witness differs from rejecting the existential
postcondition. For input `[2, 1]`, index `0` and candidate `1`, the witness
`[2, 1]` is unsorted, `[1]` has the wrong length, and `[1, 1]` is not a
permutation. None falsifies the original Lean postcondition, because the valid
witness `[1, 2]` still exists. Likewise an index certificate `[0, 0]` has duplicate
entries, `[0, 2]` has an out-of-range entry, and output data `[]` has the wrong
length; these are absent from the original Lean output altogether.

Predicates for supplied certificates are finitely decidable. However, making a
correct scalar fail because of one supplied bad certificate would conjoin a new
requirement to the original existential proposition. That decision would cease
to satisfy `post_equiv`. Separate certificate-level tests could evaluate those
predicates, but their verdicts would test a different interface from the original
Lean postcondition. The differential results here therefore cover scalar
selection with valid adapter certificates. They do not demonstrate rejection of
malformed certificates or detection of weakened length, sortedness, permutation
or index-validity clauses. In particular, Lean's enumeration checks unsorted
permutations, but SPARK always receives a sorted certificate, so a weakened
SPARK ordering predicate could go undetected by this population.

The seeded control drops only selected-value equality. It retains the input
precondition, output-data length, sortedness and sorted permutation checks, and
the original output-permutation witness contract. Catching this control is
evidence for the selected-value clause only; it does not establish sensitivity
to weakening any certificate clause.

The generator's `DESCRIPTION` carries this scope into the generated
[results](../../results/k_smallest/results.md), including their portable JSON.
