# Kruskal certificate coverage

Graph-path and tree-path cases compare the supplied path with the corresponding
clauses in the original Lean predicate. Graph witnesses use the original graph
precondition and bounded endpoints. Tree witnesses use a spanning tree and
bounded endpoints; their precondition permits a tree whose weight is not
minimum and a directed graph that is not strongly connected.

New cases independently fail source equality, destination equality and edge-step
validity in both modes. Each named control drops one of those three conjuncts
and retains nonemptiness and the other clauses. Their `certificate_checks`
records require exactly one false conjunct. Valid examples accompany both modes.
The gate requires all six named controls to be caught. Existing cases retain
their step-omission controls and their original comparison meaning.

Nonemptiness cannot fail alone while endpoint equalities hold: the original
Lean `head?` and `getLast?` equalities require a nonempty path. The original
graph and tree certificate-equivalence theorems are included in the structured
admission audit, together with their distinct input-equivalence theorems.

The main tree mode continues to check `Lemma_Optimal` against every enumerated
spanning competitor, including repeated triples. Its scalar/tree verdict is
separate from the supplied-path modes.
