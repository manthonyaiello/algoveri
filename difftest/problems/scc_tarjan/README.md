# SCC supplied certificates

Existing component-result cases keep their original comparisons. The internal
certificate mode instantiates the original internal path existential for two
members of the same component and executes `Witness_Path` on that supplied
list. Source, destination and edge-step validity each fail alone in a new case;
the corresponding control retains every other conjunct.

The maximality mode supplies a valid forward path between distinct singleton
components and an arbitrary nonempty return list with the reverse endpoints.
It compares Lean's negated return-path predicate with `Lemma_Maximal`, including
an invalid proposed return walk that must be accepted and a valid return walk
that must be rejected. The control weakens only the return-path prohibition.
These lists preserve every endpoint and component-membership precondition.

Path nonemptiness cannot fail alone while an optional endpoint equality holds.
The maximality precondition requires a nonempty return list, so its original
Lean path predicate reduces to the same consecutive-edge predicate negated by
SPARK's postcondition. The supplied-return equivalence theorem records this
domain condition explicitly. Certificate rejection is separate from rejection
of the full existential component predicate.
