# Prim path certificates

Existing spanning-tree cases retain their original scalar/result comparison.
The graph-path mode executes `Witness_Graph_Path`; the tree-path mode executes
`Witness_Tree_Path`. Both receive the case's independently supplied path instead
of invoking a search. Lean decides the corresponding original existential path
body. The graph mode keeps directed adjacency, and the tree mode keeps the
original undirected selected-edge relation.

Both modes independently fail source, destination and step validity and supply
a control dropping exactly that conjunct. All cases preserve the opposite
endpoint, nonemptiness and the original witness input requirements. Graph and
tree certificate decisions are separate from whether a minimum tree exists.

Nonemptiness cannot fail alone while an optional endpoint equality holds.
Tree cardinality, edge validity and spanning are witness-domain requirements;
the existing result cases continue to challenge those predicates. Existing
`Lemma_Minimum` competitors retain their full spanning-tree filter and the
existing nonminimum-result counterexamples.
