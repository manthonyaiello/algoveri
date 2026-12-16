# Supplied path certificates

Scalar cases keep their original comparisons. Supplied-path cases instantiate
the path existential in the original Lean reachability predicate and execute
`Witness_Path` against that same list in SPARK. Each source, destination and
edge-step clause has an isolated failure and a control dropping only that
clause.

Nonemptiness cannot fail alone while either optional endpoint equality holds.
The original `Lemma_Reachable` is called on the canonical connecting path when
a scalar candidate is false. The scalar control omits that call, testing the
reachability conclusion as a whole. Supplied-path controls change only the
witness postcondition; they do not change the lemma's path or endpoint
preconditions. The scalar caller still supplies only valid connecting paths,
so a mutation admitting additional paths to the lemma remains untested.

An invalid path lies outside the original lemma's implication guard. Testing
that guard would require a separate comparison of the implication, including
its vacuous cases, and a control changing the guard. Rejecting an invalid
existential witness does not establish that coverage. The supplied-path mode
compares the existential body separately from the scalar postcondition.
