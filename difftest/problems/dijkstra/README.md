# Dijkstra supplied path certificates

Existing distance-vector cases retain their original comparisons and canonical
path search. A separate witness mode supplies a path to `Witness_Path` and
compares the instantiated attaining-path body in Lean. Source, destination,
step validity and weight equality each have an isolated SPARK conjunct failure
and a control dropping only that conjunct. A separate competing-path mode
executes `Lemma_No_Shorter` on the supplied valid path and independently weakens
distance presence or the weight lower bound.

Lean's original weight predicate is relational. The finite weight lookup and
sum are proved equivalent to that predicate on valid paths in well-formed
graphs. On an invalid path the full attaining conjunction already rejects;
the deterministic weight sum remains defined so the step control can retain
its weight equality. The step fixture uses a missing edge of default weight
zero. Its other SPARK witness clauses hold, while Lean rejects the full
original attaining conjunction.

The original relational weight witness itself requires every consecutive edge.
Lean's edge-step clause therefore cannot fail alone while that weight witness
holds. The step probe isolates the SPARK clause and compares the complete
original Lean attaining body, which rejects the invalid path. It does not claim
independent failure of Lean's logically dependent step and weight clauses.

Nonemptiness follows from either optional endpoint equality. The competing
path's endpoint bound follows from a bounded source, valid steps and graph
well-formedness. A missing distance has no value to compare: the presence
control retains the weight bound whenever the distance is present. These
domain conditions explain the dependent clauses and avoid reading an absent
distance. Certificate decisions are separate from the scalar existential.
