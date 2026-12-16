/-! Finite edge-subset decisions for bipartite matching cardinality. -/

namespace DiffTest

/-- Check metadata and adjacency targets over the finite left domain. -/
def pre (g : MaxMatchingGraph) : Prop :=
  g.left_size ≤ 1000 ∧ g.right_size ≤ 1000 ∧ g.adj.size = g.left_size ∧
    ∀ u : Fin g.left_size, ∀ v ∈ g.adj.getD u #[], v < g.right_size

/-- Decide the bounded input obligations. -/
instance preDecidable (g : MaxMatchingGraph) : Decidable (pre g) := by
  unfold pre
  infer_instance

/-- Collect each distinct stored edge with a valid left endpoint. -/
def edges (g : MaxMatchingGraph) : Finset (Nat × Nat) :=
  ((List.range g.left_size).flatMap fun u =>
    (g.adj.getD u #[]).toList.map fun v => (u, v)).toFinset

/-- Membership in the finite edge universe is the original edge predicate. -/
theorem mem_edges (g : MaxMatchingGraph) (e : Nat × Nat) :
    e ∈ edges g ↔ g.has_edge e.1 e.2 := by
  simp [edges, MaxMatchingGraph.has_edge, List.mem_flatMap, List.mem_map,
    Prod.ext_iff, and_left_comm]

/-- Require distinct pairs to have distinct endpoints. -/
def disjoint (s : Finset (Nat × Nat)) : Prop :=
  ∀ e1 ∈ s, ∀ e2 ∈ s, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2

/-- Decide endpoint disjointness by finite pair iteration. -/
instance disjointDecidable (s : Finset (Nat × Nat)) : Decidable (disjoint s) := by
  unfold disjoint
  infer_instance

/-- Enumerate all disjoint subsets of the stored edge universe. -/
def matchings (g : MaxMatchingGraph) : Finset (Finset (Nat × Nat)) :=
  (edges g).powerset.filter disjoint

/-- Finite subsets characterize validity, disjointness and list distinctness. -/
theorem list_matching (g : MaxMatchingGraph) (m : Matching) :
    is_matching g m ↔ m.edges.Nodup ∧ m.edges.toFinset ∈ matchings g := by
  simp only [is_matching, Matching.is_valid, Matching.is_disjoint,
    matchings, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    List.mem_toFinset, mem_edges, disjoint]
  constructor
  · rintro ⟨hv, hd, hn⟩
    exact ⟨hn, hv, fun e1 h1 e2 h2 => hd e1 e2 h1 h2⟩
  · rintro ⟨hn, hv, hd⟩
    exact ⟨hv, fun e1 e2 h1 h2 => hd e1 h1 e2 h2, hn⟩

/-- Every finite matching subset has an original matching of the same size. -/
theorem subset_matching (g : MaxMatchingGraph) (s : Finset (Nat × Nat))
    (hs : s ∈ matchings g) :
    is_matching g ⟨s.toList⟩ ∧ (Matching.mk s.toList).size = s.card := by
  constructor
  · apply (list_matching g _).mpr
    simpa using And.intro s.nodup_toList hs
  · simp [Matching.size]

/-- Decide attainment and the upper bound over every finite matching subset. -/
def post (g : MaxMatchingGraph) (k : Nat) : Prop :=
  (∃ s ∈ matchings g, s.card = k) ∧ ∀ s ∈ matchings g, s.card ≤ k

/-- Decide both finite cardinality obligations. -/
instance postDecidable (g : MaxMatchingGraph) (k : Nat) : Decidable (post g k) := by
  unfold post
  infer_instance

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (g : MaxMatchingGraph) :
    pre g ↔ max_bipartite_matching_precond g := by
  constructor
  · rintro ⟨hl, hr, ha, hv⟩
    exact ⟨⟨ha, fun u hu => hv ⟨u, hu⟩⟩, hl, hr⟩
  · rintro ⟨⟨ha, hv⟩, hl, hr⟩
    exact ⟨hl, hr, ha, fun u => hv u u.isLt⟩

/-- Ordering disappears under distinctness, preserving the original maximum size. -/
theorem post_equiv (g : MaxMatchingGraph) (k : Nat)
    (h : max_bipartite_matching_precond g) :
    post g k ↔ max_bipartite_matching_postcond g k h := by
  change post g k ↔ (∃ m, is_matching g m ∧ m.size = k) ∧
    (∀ m, is_matching g m → m.size ≤ k)
  constructor
  · rintro ⟨⟨s, hs, hk⟩, upper⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨hm, hc⟩ := subset_matching g s hs
      exact ⟨⟨s.toList⟩, hm, hc.trans hk⟩
    · intro m hm
      obtain ⟨hn, hs⟩ := (list_matching g m).mp hm
      simpa [Matching.size, List.toFinset_card_of_nodup hn] using upper _ hs
  · rintro ⟨⟨m, hm, hk⟩, upper⟩
    obtain ⟨hn, hs⟩ := (list_matching g m).mp hm
    refine ⟨⟨m.edges.toFinset, hs, ?_⟩, ?_⟩
    · simpa [Matching.size, List.toFinset_card_of_nodup hn] using hk
    · intro s hs
      obtain ⟨hm, hc⟩ := subset_matching g s hs
      simpa [hc] using upper ⟨s.toList⟩ hm

/-- Check a supplied finite matching against the original existential's body. -/
def certificate (g : MaxMatchingGraph) (k : Nat) (s : Finset (Nat × Nat)) : Prop :=
  (∀ e ∈ s, g.has_edge e.1 e.2) ∧ disjoint s ∧ s.card = k

/-- Decide finite edge validity, endpoint disjointness and cardinality. -/
instance certificateDecidable (g : MaxMatchingGraph) (k : Nat) (s : Finset (Nat × Nat)) :
    Decidable (certificate g k s) := by
  unfold certificate MaxMatchingGraph.has_edge
  infer_instance

/-- A supplied set instantiates the original duplicate-free matching witness. -/
theorem certificate_equiv (g : MaxMatchingGraph) (k : Nat) (s : Finset (Nat × Nat)) :
    certificate g k s ↔ is_matching g ⟨s.toList⟩ ∧ (Matching.mk s.toList).size = k := by
  constructor
  · rintro ⟨hv, hd, hc⟩
    refine ⟨⟨?_, ?_, s.nodup_toList⟩, ?_⟩
    · intro e he
      exact hv e (Finset.mem_toList.mp he)
    · intro e1 e2 h1 h2 hne
      exact hd e1 (Finset.mem_toList.mp h1) e2 (Finset.mem_toList.mp h2) hne
    · simpa [Matching.size] using hc
  · rintro ⟨⟨hv, hd, _⟩, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      exact hv e (Finset.mem_toList.mpr he)
    · intro e1 h1 e2 h2 hne
      exact hd e1 e2 (Finset.mem_toList.mpr h1) (Finset.mem_toList.mpr h2) hne
    · simpa [Matching.size] using hc

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one natural endpoint pair for a supplied matching. -/
def decodeEdge (j : Lean.Json) : Except String (Nat × Nat) := do
  let fields ← j.getArr?
  if fields.size != 2 then throw "expected matching edge pair"
  pure (← natural fields[0]!, ← natural fields[1]!)

/-- Decode graph metadata and the candidate scalar, then decide original contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let left ← natural (← input.getObjVal? "left")
  let right ← natural (← input.getObjVal? "right")
  let adj ← (← (← input.getObjVal? "adj").getArr?).mapM fun row => do
    (← row.getArr?).mapM natural
  let candidate ← j.getObjVal? "candidate"
  let k ← natural (← candidate.getObjVal? "size")
  let g : MaxMatchingGraph := ⟨left, right, adj⟩
  let accepted := decide (pre g)
  if !accepted then return verdict id false none
  let supplied ← match j.getObjVal? "certificate" with
    | .error _ => pure false
    | .ok value => value.getBool?
  let checked ← if supplied then do
    let pairs ← (← (← candidate.getObjVal? "witness").getArr?).toList.mapM decodeEdge
    pure (decide (certificate g k pairs.toFinset))
  else pure (decide (post g k))
  pure (verdict id true (some checked))

end DiffTest

/-- Interpret a shard with the shared case-local exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
