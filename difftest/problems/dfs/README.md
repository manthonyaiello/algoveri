# Supplied path certificates

Scalar cases keep their original comparisons. Supplied-path cases instantiate
the path existential in the original Lean reachability predicate and execute
`Witness_Path` against that same list in SPARK. Each source, destination and
edge-step clause has an isolated failure and a control dropping only that
clause. 

Nonemptiness cannot fail alone while either optional endpoint equality holds.
The universal lemma uses the same path domain. These supplied-path tests cover
its path and endpoint predicates; the existing scalar cases retain the lemma's
reachability-result checks. A bad supplied path is judged separately from
the existential scalar postcondition.
