/-! Finite closed-set decisions for directed strongly connected components. -/

namespace DiffTest

/-- Enumerate graph vertices and their stored targets. -/
def pre (g : SCCGraph) : Prop :=
  (∀ u : Fin g.adj.size, ∀ v ∈ g.adj.getD u.val #[], v < g.adj.size) ∧ g.size ≤ 1000

/-- Decide the finite input predicate. -/
instance preDecidable (g : SCCGraph) : Decidable (pre g) := by
  unfold pre
  infer_instance

/-- The enumerated input predicate preserves the original conjuncts. -/
theorem pre_equiv (g : SCCGraph) : pre g ↔ find_sccs_precond g := by
  constructor
  · rintro ⟨hw, hn⟩
    exact ⟨fun u hu => hw ⟨u, hu⟩, hn⟩
  · rintro ⟨hw, hn⟩
    exact ⟨fun u => hw u.val u.isLt, hn⟩

/-- A vertex set contains every destination of its members' outgoing edges. -/
def closed (g : SCCGraph) (a : Finset Nat) : Prop :=
  ∀ u ∈ a, u < g.size → ∀ v ∈ g.adj.getD u #[], v ∈ a

/-- Enumerate members and stored edges to decide closure. -/
instance closedDecidable (g : SCCGraph) (a : Finset Nat) : Decidable (closed g a) := by
  unfold closed
  infer_instance

/-- Include endpoints so that singleton paths outside the graph retain their meaning. -/
def endpoints (g : SCCGraph) (s t : Nat) : Finset Nat := Finset.range g.size ∪ {s, t}

/-- Reachability means membership in every closed subset containing the source. -/
def reach (g : SCCGraph) (s t : Nat) : Prop :=
  ∀ a ∈ (endpoints g s t).powerset, s ∈ a → closed g a → t ∈ a

/-- Enumerate a finite powerset to decide reachability. -/
instance reachDecidable (g : SCCGraph) (s t : Nat) : Decidable (reach g s t) := by
  unfold reach
  infer_instance

/-- The indexed original path predicate is a nonempty edge chain. -/
theorem path_chain (g : SCCGraph) (p : List Nat) :
    g.is_path p ↔ p ≠ [] ∧ p.IsChain g.has_edge := by
  rw [SCCGraph.is_path, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨List.ne_nil_of_length_pos hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi
  · rintro ⟨hn, he⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi

/-- Singleton paths establish reflexive reachability. -/
theorem path_self (g : SCCGraph) (s : Nat) : g.has_path s s := by
  exact ⟨[s], (path_chain g [s]).mpr ⟨by simp, by simp⟩, by simp, by simp⟩

/-- Append one directed edge to an original path. -/
theorem path_step (g : SCCGraph) (s u v : Nat)
    (hr : g.has_path s u) (he : g.has_edge u v) : g.has_path s v := by
  obtain ⟨p, hp, hs, hu⟩ := hr
  obtain ⟨hn, hc⟩ := (path_chain g p).mp hp
  refine ⟨p ++ [v], (path_chain g _).mpr ⟨by simp, ?_⟩, ?_, by simp⟩
  · apply hc.append (by simp)
    intro x hx y hy
    have hx' : u = x := by simpa [hu] using hx
    have hy' : v = y := by simpa using hy
    simpa [hx', hy'] using he
  · simpa [List.head?_append_of_ne_nil _ hn] using hs

/-- Every original path preserves a closed set containing its first vertex. -/
theorem path_closed (g : SCCGraph) (s t : Nat) (hr : g.has_path s t)
    (a : Finset Nat) (hs : s ∈ a) (hc : closed g a) : t ∈ a := by
  obtain ⟨p, hp, hfirst, hlast⟩ := hr
  obtain ⟨hn, chain⟩ := (path_chain g p).mp hp
  have first : p.head hn = s := by simpa [List.head?_eq_some_head hn] using hfirst
  have last : p.getLast hn = t := by simpa [List.getLast?_eq_some_getLast hn] using hlast
  have allmem := List.IsChain.induction (fun x => x ∈ a) p chain
    (fun {_ _} he hm => hc _ hm he.1 _ he.2)
    (fun _ => first ▸ hs)
  exact last ▸ allmem _ (List.getLast_mem hn)

/-- Finite closed-set reachability equals the existential over all original paths. -/
theorem reach_equiv (g : SCCGraph) (s t : Nat) (hw : g.well_formed) :
    reach g s t ↔ g.has_path s t := by
  constructor
  · intro hf
    classical
    let a := (endpoints g s t).filter (g.has_path s)
    have ha : a ∈ (endpoints g s t).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hs : s ∈ a := Finset.mem_filter.mpr ⟨by simp [endpoints], path_self g s⟩
    have hc : closed g a := by
      intro u hu hub v hv
      have hr := (Finset.mem_filter.mp hu).2
      have vb := hw u hub v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_range.mpr vb),
        path_step g s u v hr ⟨hub, hv⟩⟩
    exact (Finset.mem_filter.mp (hf a ha hs hc)).2
  · intro hr a _ hs hc
    exact path_closed g s t hr a hs hc

/-- Enumerate component members for inter-component reachability. -/
def cross (g : SCCGraph) (c d : List Nat) : Prop :=
  ∃ u ∈ c, ∃ v ∈ d, reach g u v

/-- Decide inter-component reachability on concrete lists. -/
instance crossDecidable (g : SCCGraph) (c d : List Nat) : Decidable (cross g c d) := by
  unfold cross
  infer_instance

/-- Finite component reachability preserves the original endpoint quantifiers. -/
theorem cross_equiv (g : SCCGraph) (c d : List Nat) (hw : g.well_formed) :
    cross g c d ↔ g.scc_has_path c d := by
  simp only [cross, SCCGraph.scc_has_path, reach_equiv g _ _ hw]
  aesop

/-- Preserve partition, nonemptiness, ranges, connectivity and maximality. -/
def post (g : SCCGraph) (cs : List (List Nat)) : Prop :=
  (cs.Nodup ∧
    (∀ u : Fin g.size, ∃ c ∈ cs, u.val ∈ c) ∧
    (∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∀ u ∈ c, u ∉ d)) ∧
  (∀ c ∈ cs, c.length > 0 ∧ (∀ u ∈ c, u < g.size) ∧
    ∀ u ∈ c, ∀ v ∈ c, reach g u v ∧ reach g v u) ∧
  (∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → cross g c d → ¬ cross g d c)

/-- Every postcondition quantifier ranges over finite stored data. -/
instance postDecidable (g : SCCGraph) (cs : List (List Nat)) : Decidable (post g cs) := by
  unfold post
  infer_instance

/-- The finite output predicate is equivalent for every candidate and valid input. -/
theorem post_equiv (g : SCCGraph) (cs : List (List Nat)) (h : find_sccs_precond g) :
    post g cs ↔ find_sccs_postcond g cs h := by
  have coverage : (∀ u : Fin g.size, ∃ c ∈ cs, u.val ∈ c) ↔
      (∀ u, u < g.size → ∃ c, c ∈ cs ∧ u ∈ c) := by
    constructor
    · intro hc u hu
      exact hc ⟨u, hu⟩
    · intro hc u
      exact hc u.val u.isLt
  simp only [post, find_sccs_postcond, SCCGraph.is_valid_scc_result,
    SCCGraph.is_partition, SCCGraph.is_strongly_connected,
    SCCGraph.is_maximal_scc_structure, coverage, reach_equiv g _ _ h.1,
    cross_equiv g _ _ h.1]
  constructor
  · rintro ⟨⟨hn, hc, hd⟩, hs, hm⟩
    refine ⟨⟨hn, hc, ?_⟩, ?_, ?_⟩
    · exact fun c d hcm hdm hne u hu => hd c hcm d hdm hne u hu
    · intro c hcm
      obtain ⟨hne, hv, hp⟩ := hs c hcm
      exact ⟨hne, hv, fun u v hu hv => hp u hu v hv⟩
    · exact fun c d hcm hdm hne => hm c hcm d hdm hne
  · rintro ⟨⟨hn, hc, hd⟩, hs, hm⟩
    refine ⟨⟨hn, hc, ?_⟩, ?_, ?_⟩
    · exact fun c hcm d hdm hne u hu => hd c d hcm hdm hne u hu
    · intro c hcm
      obtain ⟨hne, hv, hp⟩ := hs c hcm
      exact ⟨hne, hv, fun u hu v hv => hp u v hu hv⟩
    · exact fun c hcm d hdm hne => hm c d hcm hdm hne

/-- Decide stored edges for independently supplied SCC path certificates. -/
instance suppliedEdgeDecidable (g : SCCGraph) (u v : Nat) : Decidable (g.has_edge u v) :=
  inferInstanceAs (Decidable (u < g.adj.size ∧ v ∈ g.adj.getD u #[]))

/-- Instantiate the original internal-reachability witness body. -/
def supplied (g : SCCGraph) (s t : Nat) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain g.has_edge ∧ p.head? = some s ∧ p.getLast? = some t

/-- Decide all internal witness clauses over the supplied list. -/
instance suppliedDecidable (g : SCCGraph) (s t : Nat) (p : List Nat) :
    Decidable (supplied g s t p) := by
  unfold supplied
  infer_instance

/-- The finite internal witness body is the original path and endpoint conjunction. -/
theorem supplied_equiv (g : SCCGraph) (s t : Nat) (p : List Nat) :
    supplied g s t p ↔ g.is_path p ∧ p.head? = some s ∧ p.getLast? = some t := by
  simp only [supplied, path_chain, and_assoc]

/-- Nonempty return paths retain the original maximality prohibition. -/
theorem supplied_return_equiv (g : SCCGraph) (q : List Nat) (hn : q ≠ []) :
    (¬ q.IsChain g.has_edge) ↔ ¬ g.is_path q := by
  constructor
  · intro h hp
    exact h ((path_chain g q).mp hp).2
  · intro h hc
    exact h ((path_chain g q).mpr ⟨hn, hc⟩)

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode unbounded natural-valued adjacency and component lists. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let adj ← (← (← input.getObjVal? "adj").getArr?).mapM
    (fun row => do (← row.getArr?).mapM natural)
  let result ← (← (← j.getObjVal? "candidate").getArr?).toList.mapM
    (fun row => do (← row.getArr?).toList.mapM natural)
  let g : SCCGraph := ⟨adj⟩
  let accepted := decide (pre g)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    let s ← natural (← rawCertificate.getObjVal? "start")
    let t ← natural (← rawCertificate.getObjVal? "end")
    let kind ← (← rawCertificate.getObjVal? "kind").getStr?
    let checked := if kind == "maximal" then decide (¬ p.IsChain g.has_edge)
                   else decide (supplied g s t p)
    return verdict id accepted (if accepted then some checked else none)
  pure (verdict id accepted (if accepted then some (decide (post g result)) else none))

end DiffTest

/-- Interpret SCC candidates with a separate exception boundary for every case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
