# Supplied cycle certificates

Scalar cases retain their original Boolean or optional-order comparison. A
separate mode instantiates the original cycle existential with a supplied path
and executes the original `Witness_Cycle` contract in SPARK. Edge-step validity,
length greater than one and endpoint closure each receive an isolated false
case and a control weakening only that conjunct. A singleton isolates length;
a nonclosed edge isolates closure; a closed nonedge walk isolates step validity.

Nonemptiness follows from length greater than one, so it cannot fail alone.
The universal `Lemma_No_Cycle` uses the same cycle predicate. Its existing
scalar counterexamples remain in place, and supplied paths now vary the
constituent predicate shared by the witness and the universal obligation.
