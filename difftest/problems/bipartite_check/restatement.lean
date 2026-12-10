/-! Finite decisions for directed graph two-coloring contracts. -/

namespace DiffTest

/-- Check each stored vertex and adjacency member. -/
def pre (g : BipartiteGraph) : Prop :=
  ∀ u : Fin g.adj.size, ∀ v ∈ g.adj.getD u.val #[], v < g.adj.size

/-- Decide the finite graph input predicate. -/
instance preDecidable (g : BipartiteGraph) : Decidable (pre g) :=
  inferInstanceAs (Decidable (∀ u : Fin g.adj.size,
    ∀ v ∈ g.adj.getD u.val #[], v < g.adj.size))

/-- The finite precondition agrees with the original on every graph. -/
theorem pre_equiv (g : BipartiteGraph) : pre g ↔ check_bipartite_precond g := by
  constructor
  · intro h u hu v hv
    exact h ⟨u, hu⟩ v hv
  · intro h u v hv
    exact h u.val u.isLt v hv

/-- Check the length and all finite endpoint pairs. -/
def coloring (g : BipartiteGraph) (c : Array Bool) : Prop :=
  c.size = g.size ∧ ∀ u : Fin g.adj.size, ∀ v : Fin c.size,
    v.val ∈ g.adj.getD u.val #[] → c.getD u.val false ≠ c.getD v.val false

/-- Decide the bounded coloring predicate. -/
instance coloringDecidable (g : BipartiteGraph) (c : Array Bool) :
    Decidable (coloring g c) :=
  inferInstanceAs (Decidable (c.size = g.size ∧
    ∀ u : Fin g.adj.size, ∀ v : Fin c.size,
      v.val ∈ g.adj.getD u.val #[] → c.getD u.val false ≠ c.getD v.val false))

/-- Finite endpoint checks agree with the original coloring predicate. -/
theorem coloring_equiv (g : BipartiteGraph) (c : Array Bool) :
    coloring g c ↔ g.is_valid_coloring c := by
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, ?_⟩
    intro u v hedge _ hv
    exact h ⟨u, hedge.1⟩ ⟨v, hv⟩ hedge.2
  · rintro ⟨hlen, h⟩
    refine ⟨hlen, ?_⟩
    intro u v hv
    exact h u.val v.val ⟨u.isLt, hv⟩ (by simpa [BipartiteGraph.size, hlen] using u.isLt) v.isLt

/-- Every fixed-length coloring is the array of a finite Boolean function. -/
theorem coloring_exists_equiv (g : BipartiteGraph) :
    (∃ f : Fin g.adj.size → Bool, coloring g (Array.ofFn f)) ↔ g.is_bipartite := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨Array.ofFn f, (coloring_equiv g _).mp hf⟩
  · rintro ⟨c, hc⟩
    have hlen : c.size = g.adj.size := hc.1
    let f : Fin g.adj.size → Bool := fun i => c[i.val]'(by omega)
    have heq : Array.ofFn f = c := by
      apply Array.ext
      · simpa using hlen.symm
      · intro i hi hj
        simp [f]
    exact ⟨f, by simpa only [heq] using (coloring_equiv g c).mpr hc⟩

/-- Check a supplied coloring or exclude every fixed-length Boolean coloring. -/
def post (g : BipartiteGraph) (result : Option (Array Bool)) : Prop :=
  match result with
  | some c => coloring g c
  | none => ∀ f : Fin g.adj.size → Bool, ¬ coloring g (Array.ofFn f)

/-- Decide the finite output predicate, including the exhaustive rejection branch. -/
instance postDecidable (g : BipartiteGraph) (result : Option (Array Bool)) :
    Decidable (post g result) := by
  cases result <;> unfold post <;> infer_instance

/-- The executable postcondition agrees with the original for every candidate. -/
theorem post_equiv (g : BipartiteGraph) (result : Option (Array Bool))
    (h : check_bipartite_precond g) : post g result ↔ check_bipartite_postcond g result h := by
  cases result with
  | some c => exact coloring_equiv g c
  | none =>
    change (∀ f : Fin g.adj.size → Bool, ¬ coloring g (Array.ofFn f)) ↔ ¬ g.is_bipartite
    rw [← coloring_exists_equiv]
    simp only [not_exists]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a graph and an optional Boolean coloring, then decide both predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let rows ← (← input.getObjVal? "adj").getArr?
  let adj ← rows.mapM fun row => do
    (← row.getArr?).mapM natural
  let g : BipartiteGraph := ⟨adj⟩
  let raw ← j.getObjVal? "candidate"
  let result ← if raw == .null then pure none else do
    pure (some (← (← raw.getArr?).mapM Lean.Json.getBool?))
  let accepted := decide (pre g)
  pure (verdict id accepted (if accepted then some (decide (post g result)) else none))

end DiffTest

/-- Interpret graph candidates with the shared case-local exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
