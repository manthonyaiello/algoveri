# Matching certificate coverage

Scalar cases retain the original maximum-cardinality comparison. Lean decides
the scalar predicate. SPARK executes `Witness_Matching` on the supplied set and
`Lemma_No_Larger_Matching` on every disjoint edge subset. Their candidates,
identifiers, expected verdicts and upper-bound control keep their meaning.

Supplied-matching cases compare the concrete body of the original Lean
attainment existential: `is_matching graph witness` and `witness.size = result`.
`certificate_equiv` proves this correspondence. SPARK executes the original
`Witness_Matching` without the separate maximum-cardinality lemma. One accepted
case supplies a nonmaximum matching, which confirms that the certificate verdict
is independent of the scalar maximum verdict.

| Independent conjunct | Isolated failure | Control |
|---|---|---|
| Every selected edge exists | A single edge with endpoints outside the graph | Drop edge validity |
| Distinct edges have distinct left endpoints | Two input edges share a left vertex | Drop left disjointness |
| Distinct edges have distinct right endpoints | Two input edges share a right vertex | Drop right disjointness |
| Cardinality equals the result | One valid edge with reported size two | Drop cardinality equality |

The graph, validity, opposite-side disjointness and cardinality clauses remain
checked in each control unless that clause is the named target. Each case's
`certificate_checks` records exactly one false conjunct. The gate requires each
of the four controls to be caught.

Both judges interpret the supplied witness as a set. Lean uses the set's
duplicate-free list to instantiate its original `Matching` structure; SPARK uses
its functional set. Raw duplicate wire entries therefore have no independent
certificate conjunct. The original Lean endpoint domain is `Nat`; a negative
mathematical SPARK endpoint has no supplied Lean counterpart. New certificate
cases use natural endpoints. Existing scalar cases with negative auxiliary
edges retain their original comparison.

The universal lemma's feasible-matching domain uses the same edge and
disjointness predicates exercised by the supplied-matching mode. Its independent
cardinality upper-bound control remains in the scalar cases.
