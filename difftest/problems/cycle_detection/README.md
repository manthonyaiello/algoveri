# Supplied cycle certificates

Scalar cases retain their original Boolean or optional-order comparison. A
separate mode instantiates the original cycle existential with a supplied path
and executes the original `Witness_Cycle` contract in SPARK. Edge-step validity,
length greater than one and endpoint closure each receive an isolated false
case and a control weakening only that conjunct. A singleton isolates length;
a nonclosed edge isolates closure; a closed nonedge walk isolates step validity.

Nonemptiness follows from length greater than one, so it cannot fail alone.
`Lemma_No_Cycle` has no path-domain precondition. Its precondition requires a
well-formed graph and a false result; its conclusion is `not Is_Cycle (G, P)`
for an arbitrary supplied list. Existing scalar cases call this lemma with a
canonical cycle or an empty fallback. Their broad control omits both the
witness and universal contracts.

The supplied-path controls execute only `Witness_Cycle` and retain a true
candidate. They do not exercise mutations of the lemma's precondition or its
negated cycle predicate. In particular, dropping a conjunct inside `Is_Cycle`
strengthens the negated conclusion, reversing the witness control's direction.
A separate universal-certificate mode would need to compare that negated
predicate on arbitrary lists. The named supplied-path controls establish
witness coverage only; sensitivity to individual universal clauses remains
untested.
