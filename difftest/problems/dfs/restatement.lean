/-! Finite closed-set decisions of directed reachability. -/

namespace DiffTest

/-- Enumerate vertices and stored edges for the original input predicate. -/
def pre (g : DFSGraph) (s t : Nat) : Prop :=
  (∀ u : Fin g.adj.size, ∀ v ∈ g.adj.getD u.val #[], v < g.adj.size) ∧
    s < g.adj.size ∧ t < g.adj.size

/-- Decide input well-formedness and endpoint bounds. -/
instance preDecidable (g : DFSGraph) (s t : Nat) : Decidable (pre g s t) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ _ ∧ _))

/-- A finite vertex subset is closed under every outgoing adjacency member. -/
def closed (g : DFSGraph) (a : Finset Nat) : Prop :=
  ∀ u ∈ a, ∀ v ∈ g.adj.getD u #[], v ∈ a

/-- Decide closure by enumerating stored vertices and edges. -/
instance closedDecidable (g : DFSGraph) (a : Finset Nat) : Decidable (closed g a) :=
  inferInstanceAs (Decidable (∀ u ∈ a, ∀ v ∈ g.adj.getD u #[], v ∈ a))

/-- Reachability is membership in every closed subset containing the start. -/
def finiteReach (g : DFSGraph) (s t : Nat) : Prop :=
  ∀ a ∈ (Finset.range g.adj.size).powerset, s ∈ a → closed g a → t ∈ a

/-- Enumerate the finite powerset to decide reachability. -/
instance reachDecidable (g : DFSGraph) (s t : Nat) : Decidable (finiteReach g s t) :=
  inferInstanceAs (Decidable (∀ a ∈ (Finset.range g.adj.size).powerset, _ → _ → _))

/-- The original indexed path predicate is a nonempty edge chain. -/
theorem path_chain (g : DFSGraph) (p : List Nat) :
    g.is_path p ↔ p ≠ [] ∧ p.IsChain g.has_edge := by
  rw [DFSGraph.is_path, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨List.ne_nil_of_length_pos hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi
  · rintro ⟨hn, he⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi

/-- A singleton path establishes reflexive reachability. -/
theorem reachable_self (g : DFSGraph) (s : Nat) : g.reachable s s := by
  exact ⟨[s], (path_chain g [s]).mpr ⟨by simp, by simp⟩, by simp, by simp⟩

/-- Append an edge to any existing original path. -/
theorem reachable_step (g : DFSGraph) (s u v : Nat)
    (hr : g.reachable s u) (he : g.has_edge u v) : g.reachable s v := by
  obtain ⟨p, hp, hs, hu⟩ := hr
  obtain ⟨hn, hc⟩ := (path_chain g p).mp hp
  refine ⟨p ++ [v], (path_chain g _).mpr ⟨by simp, ?_⟩, ?_, by simp⟩
  · apply hc.append (by simp)
    intro x hx y hy
    have hx' : u = x := by simpa [hu] using hx
    have hy' : v = y := by simpa using hy
    simpa [hx', hy'] using he
  · simpa [List.head?_append_of_ne_nil _ hn] using hs

/-- Original paths preserve every closed set containing their first vertex. -/
theorem reach_closed (g : DFSGraph) (s t : Nat) (hr : g.reachable s t)
    (a : Finset Nat) (hs : s ∈ a) (hc : closed g a) : t ∈ a := by
  obtain ⟨p, hp, hfirst, hlast⟩ := hr
  obtain ⟨hn, chain⟩ := (path_chain g p).mp hp
  have first : p.head hn = s := by simpa [List.head?_eq_some_head hn] using hfirst
  have last : p.getLast hn = t := by simpa [List.getLast?_eq_some_getLast hn] using hlast
  have allmem := List.IsChain.induction (fun x => x ∈ a) p chain
    (fun {_ _} he hm => hc _ hm _ he.2)
    (fun _ => first ▸ hs)
  exact last ▸ allmem _ (List.getLast_mem hn)

/-- The finite closed-set test is equivalent to the original existential over paths. -/
theorem reach_equiv (g : DFSGraph) (s t : Nat)
    (h : dfs_check_reachability_precond g s t) : finiteReach g s t ↔ g.reachable s t := by
  constructor
  · intro hf
    classical
    let a := (Finset.range g.adj.size).filter (g.reachable s)
    have ha : a ∈ (Finset.range g.adj.size).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hs : s ∈ a := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, reachable_self g s⟩
    have hc : closed g a := by
      intro u hu v hv
      obtain ⟨huBound, huReach⟩ := Finset.mem_filter.mp hu
      have hub := Finset.mem_range.mp huBound
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.1 u hub v hv),
        reachable_step g s u v huReach ⟨hub, hv⟩⟩
    exact (Finset.mem_filter.mp (hf a ha hs hc)).2
  · intro hr a _ hs hc
    exact reach_closed g s t hr a hs hc

/-- Decide candidate Boolean equality with finite reachability. -/
def post (g : DFSGraph) (s t : Nat) (result : Bool) : Prop :=
  result = decide (finiteReach g s t)

/-- Compute the candidate predicate. -/
instance postDecidable (g : DFSGraph) (s t : Nat) (result : Bool) :
    Decidable (post g s t result) :=
  inferInstanceAs (Decidable (result = decide (finiteReach g s t)))

/-- The finite precondition preserves all original conjuncts. -/
theorem pre_equiv (g : DFSGraph) (s t : Nat) :
    pre g s t ↔ dfs_check_reachability_precond g s t := by
  constructor
  · rintro ⟨hw, hs, ht⟩
    exact ⟨fun u hu => hw ⟨u, hu⟩, hs, ht⟩
  · rintro ⟨hw, hs, ht⟩
    exact ⟨fun u => hw u.val u.isLt, hs, ht⟩

/-- The candidate decision is equivalent to the unchanged original postcondition. -/
theorem scalar_post_equiv (g : DFSGraph) (s t : Nat) (result : Bool)
    (h : dfs_check_reachability_precond g s t) :
    post g s t result ↔ dfs_check_reachability_postcond g s t result h := by
  unfold post dfs_check_reachability_postcond
  rw [← propext (reach_equiv g s t h)]
  cases result <;> simp

/-- Decide a stored adjacency step in a supplied path. -/
instance suppliedEdgeDecidable (g : DFSGraph) (u v : Nat) : Decidable (g.has_edge u v) :=
  inferInstanceAs (Decidable (u < g.adj.size ∧ v ∈ g.adj.getD u #[]))

/-- Instantiate the original path existential with a supplied finite list. -/
def supplied (g : DFSGraph) (s t : Nat) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain g.has_edge ∧ p.head? = some s ∧ p.getLast? = some t

/-- Decide every supplied path clause over its stored vertices. -/
instance suppliedDecidable (g : DFSGraph) (s t : Nat) (p : List Nat) :
    Decidable (supplied g s t p) := by
  unfold supplied
  infer_instance

/-- Supplied paths preserve the original witness's path and endpoint clauses. -/
theorem supplied_equiv (g : DFSGraph) (s t : Nat) (p : List Nat) :
    supplied g s t p ↔
      g.is_path p ∧ p.head? = some s ∧ p.getLast? = some t := by
  simp only [supplied, path_chain, and_assoc]

/-- Audit the supplied-certificate bridge alongside the scalar equivalence. -/
theorem post_equiv (g : DFSGraph) (s t : Nat) (result : Bool)
    (h : dfs_check_reachability_precond g s t) :
    post g s t result ↔ dfs_check_reachability_postcond g s t result h := by
  exact And.left ⟨scalar_post_equiv g s t result h, supplied_equiv g s t []⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a graph and Boolean candidate without restricting Lean naturals. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let adj ← (← (← input.getObjVal? "adj").getArr?).mapM
    (fun row => do (← row.getArr?).mapM natural)
  let s ← natural (← input.getObjVal? "start")
  let t ← natural (← input.getObjVal? "target")
  let result ← (← j.getObjVal? "candidate").getBool?
  let g : DFSGraph := ⟨adj⟩
  let accepted := decide (pre g s t)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    return verdict id accepted (if accepted then some (decide (supplied g s t p)) else none)
  pure (verdict id accepted (if accepted then some (decide (post g s t result)) else none))

end DiffTest

/-- Interpret all graph cases with per-case exception boundaries. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
