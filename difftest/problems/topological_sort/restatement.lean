/-! Finite closed-set decisions of cycles and topological orders. -/

namespace DiffTest

/-- Enumerate every vertex and adjacency member. -/
def pre (g : TopoGraph) : Prop :=
  ∀ u : Fin g.adj.size, ∀ v ∈ g.adj.getD u.val #[], v < g.adj.size

/-- Decide the finite input predicate. -/
instance preDecidable (g : TopoGraph) : Decidable (pre g) :=
  inferInstanceAs (Decidable (∀ u : Fin g.adj.size, _))

/-- A vertex subset contains every successor of its members. -/
def closed (g : TopoGraph) (a : Finset Nat) : Prop :=
  ∀ u ∈ a, ∀ v ∈ g.adj.getD u #[], v ∈ a

/-- Decide closure over stored edges. -/
instance closedDecidable (g : TopoGraph) (a : Finset Nat) : Decidable (closed g a) :=
  inferInstanceAs (Decidable (∀ u ∈ a, ∀ v ∈ g.adj.getD u #[], v ∈ a))

/-- Reachability is membership in every closed subset containing the source. -/
def finiteReach (g : TopoGraph) (s t : Nat) : Prop :=
  ∀ a ∈ (Finset.range g.adj.size).powerset, s ∈ a → closed g a → t ∈ a

/-- Enumerate vertex subsets to decide reachability. -/
instance reachDecidable (g : TopoGraph) (s t : Nat) : Decidable (finiteReach g s t) :=
  inferInstanceAs (Decidable (∀ a ∈ (Finset.range g.adj.size).powerset, _ → _ → _))

/-- A nonempty original path connects the two endpoints. -/
def reachable (g : TopoGraph) (s t : Nat) : Prop :=
  ∃ p, g.is_path p ∧ p.head? = some s ∧ p.getLast? = some t

/-- The indexed original path is a nonempty edge chain. -/
theorem path_chain (g : TopoGraph) (p : List Nat) :
    g.is_path p ↔ p ≠ [] ∧ p.IsChain g.has_edge := by
  rw [TopoGraph.is_path, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨List.ne_nil_of_length_pos hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi
  · rintro ⟨hn, he⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi

/-- A singleton path connects a vertex to itself. -/
theorem reachable_self (g : TopoGraph) (s : Nat) : reachable g s s := by
  exact ⟨[s], (path_chain g [s]).mpr ⟨by simp, by simp⟩, by simp, by simp⟩

/-- Extend an original path by one edge. -/
theorem reachable_step (g : TopoGraph) (s u v : Nat)
    (hr : reachable g s u) (he : g.has_edge u v) : reachable g s v := by
  obtain ⟨p, hp, hs, hu⟩ := hr
  obtain ⟨hn, hc⟩ := (path_chain g p).mp hp
  refine ⟨p ++ [v], (path_chain g _).mpr ⟨by simp, ?_⟩, ?_, by simp⟩
  · apply hc.append (by simp)
    intro x hx y hy
    have hx' : u = x := by simpa [hu] using hx
    have hy' : v = y := by simpa using hy
    simpa [hx', hy'] using he
  · simpa [List.head?_append_of_ne_nil _ hn] using hs

/-- Closed sets preserve membership along every original path. -/
theorem reach_closed (g : TopoGraph) (s t : Nat) (hr : reachable g s t)
    (a : Finset Nat) (hs : s ∈ a) (hc : closed g a) : t ∈ a := by
  obtain ⟨p, hp, hfirst, hlast⟩ := hr
  obtain ⟨hn, chain⟩ := (path_chain g p).mp hp
  have first : p.head hn = s := by simpa [List.head?_eq_some_head hn] using hfirst
  have last : p.getLast hn = t := by simpa [List.getLast?_eq_some_getLast hn] using hlast
  have allmem := List.IsChain.induction (fun x => x ∈ a) p chain
    (fun {_ _} he hm => hc _ hm _ he.2) (fun _ => first ▸ hs)
  exact last ▸ allmem _ (List.getLast_mem hn)

/-- The closed-set decision is equivalent to existence of an original path. -/
theorem reach_equiv (g : TopoGraph) (s t : Nat) (hw : g.well_formed)
    (hs : s < g.adj.size) : finiteReach g s t ↔ reachable g s t := by
  constructor
  · intro hf
    classical
    let a := (Finset.range g.adj.size).filter (reachable g s)
    have ha : a ∈ (Finset.range g.adj.size).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hsa : s ∈ a := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, reachable_self g s⟩
    have hc : closed g a := by
      intro u hu v hv
      obtain ⟨hub, hur⟩ := Finset.mem_filter.mp hu
      have bound := Finset.mem_range.mp hub
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hw u bound v hv),
        reachable_step g s u v hur ⟨bound, hv⟩⟩
    exact (Finset.mem_filter.mp (hf a ha hsa hc)).2
  · intro hr a _ hsa hc
    exact reach_closed g s t hr a hsa hc

/-- A cycle consists of an edge whose destination reaches its source. -/
def cycle (g : TopoGraph) : Prop :=
  ∃ u : Fin g.adj.size, ∃ v ∈ g.adj.getD u.val #[], finiteReach g v u.val

/-- Enumerate edges and closed sets to decide cycles, including self-loops. -/
instance cycleDecidable (g : TopoGraph) : Decidable (cycle g) :=
  inferInstanceAs (Decidable (∃ u : Fin g.adj.size, ∃ v ∈ g.adj.getD u.val #[], _))

/-- The finite cycle predicate preserves the original unbounded path existential. -/
theorem cycle_equiv (g : TopoGraph) (hw : g.well_formed) :
    cycle g ↔ g.graph_has_cycle := by
  constructor
  · rintro ⟨u, v, hv, hr⟩
    obtain ⟨p, hp, hfirst, hlast⟩ := (reach_equiv g v u.val hw (hw _ u.isLt _ hv)).mp hr
    obtain ⟨hn, hc⟩ := (path_chain g p).mp hp
    cases p with
    | nil => simp at hn
    | cons w tail =>
      have heq : w = v := by simpa using hfirst
      subst w
      refine ⟨u.val :: v :: tail, ?_, by simp, ?_⟩
      · apply (path_chain g _).mpr
        exact ⟨by simp, List.isChain_cons_cons.mpr ⟨⟨u.isLt, hv⟩, hc⟩⟩
      · simpa using hlast.symm
  · rintro ⟨p, hp, hlen, hend⟩
    obtain ⟨hn, hc⟩ := (path_chain g p).mp hp
    cases p with
    | nil => simp at hn
    | cons u tail =>
      cases tail with
      | nil => simp at hlen
      | cons v tail =>
        have hedge : g.has_edge u v := (List.isChain_cons_cons.mp hc).1
        have htail := (List.isChain_cons_cons.mp hc).2
        refine ⟨⟨u, hedge.1⟩, v, hedge.2, ?_⟩
        apply (reach_equiv g v u hw (hw _ hedge.1 _ hedge.2)).mpr
        exact ⟨v :: tail, (path_chain g _).mpr ⟨by simp, htail⟩, by simp,
          by simpa using hend.symm⟩

/-- Enumerate the ordering's size, coverage, distinctness and backward edges. -/
def ordering (g : TopoGraph) (o : Array Nat) : Prop :=
  o.size = g.size ∧
  (∀ n : Fin g.size, ∃ k : Fin o.size, o.getD k.val 0 = n.val) ∧
  (∀ i j : Fin o.size, i.val ≠ j.val → o.getD i.val 0 ≠ o.getD j.val 0) ∧
  (∀ i j : Fin o.size, j.val < i.val →
    ¬ (o.getD i.val 0 < g.adj.size ∧ o.getD j.val 0 ∈ g.adj.getD (o.getD i.val 0) #[]))

/-- Decide the ordering predicate over finite indices. -/
instance orderingDecidable (g : TopoGraph) (o : Array Nat) : Decidable (ordering g o) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Finite index quantifiers preserve the original ordering predicate. -/
theorem ordering_equiv (g : TopoGraph) (o : Array Nat) :
    ordering g o ↔ g.is_topological_ordering o := by
  constructor
  · rintro ⟨hs, hcov, hdup, he⟩
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨k, hk⟩ := hcov ⟨n, hn⟩
      exact ⟨k.val, k.isLt, hk⟩
    · intro i j hi hj hij
      exact hdup ⟨i, hi⟩ ⟨j, hj⟩ hij
    · intro i j hj hi
      exact he ⟨i, hi⟩ ⟨j, Nat.lt_trans hj hi⟩ hj
  · rintro ⟨hs, hcov, hdup, he⟩
    refine ⟨hs, ?_, ?_, ?_⟩
    · intro n
      obtain ⟨k, hk, heq⟩ := hcov n.val n.isLt
      exact ⟨⟨k, hk⟩, heq⟩
    · intro i j hij
      exact hdup i.val j.val i.isLt j.isLt hij
    · intro i j hj
      exact he i.val j.val hj i.isLt

/-- Decide absence or presence of a valid ordering and the corresponding cycle clause. -/
def post (g : TopoGraph) (r : Option (Array Nat)) : Prop :=
  match r with
  | none => cycle g
  | some o => ¬ cycle g ∧ ordering g o

/-- Compute the finite output predicate. -/
instance postDecidable (g : TopoGraph) (r : Option (Array Nat)) : Decidable (post g r) := by
  cases r <;> unfold post <;> infer_instance

/-- The finite input predicate equals the unchanged original. -/
theorem pre_equiv (g : TopoGraph) : pre g ↔ topological_sort_precond g := by
  constructor
  · intro h u hu
    exact h ⟨u, hu⟩
  · intro h u
    exact h u.val u.isLt

/-- The finite output predicate equals the unchanged original for every valid input. -/
theorem scalar_post_equiv (g : TopoGraph) (r : Option (Array Nat))
    (h : topological_sort_precond g) : post g r ↔ topological_sort_postcond g r h := by
  cases r <;> simp only [post, topological_sort_postcond, cycle_equiv g h, ordering_equiv]

/-- Decide a stored adjacency step in a supplied path. -/
instance suppliedEdgeDecidable (g : TopoGraph) (u v : Nat) : Decidable (g.has_edge u v) :=
  inferInstanceAs (Decidable (u < g.adj.size ∧ v ∈ g.adj.getD u #[]))

/-- Instantiate the original cycle existential with a supplied vertex list. -/
def supplied (g : TopoGraph) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain g.has_edge ∧ p.length > 1 ∧ p.head? = p.getLast?

/-- Decide every supplied cycle clause over the finite list. -/
instance suppliedDecidable (g : TopoGraph) (p : List Nat) : Decidable (supplied g p) := by
  unfold supplied
  infer_instance

/-- Supplied cycle decisions equal the unchanged original cycle predicate. -/
theorem supplied_equiv (g : TopoGraph) (p : List Nat) : supplied g p ↔ g.is_cycle p := by
  simp only [supplied, TopoGraph.is_cycle, path_chain, and_assoc]

/-- Audit the supplied-certificate bridge alongside the scalar equivalence. -/
theorem post_equiv (g : TopoGraph) (r : Option (Array Nat))
    (h : topological_sort_precond g) : post g r ↔ topological_sort_postcond g r h := by
  exact And.left ⟨scalar_post_equiv g r h, supplied_equiv g []⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode the graph and optional ordering with unbounded natural values. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let adj ← (← (← input.getObjVal? "adj").getArr?).mapM
    (fun row => do (← row.getArr?).mapM natural)
  let raw ← j.getObjVal? "candidate"
  let result ← if raw == Lean.Json.null then pure none else do
    pure (some (← (← raw.getArr?).mapM natural))
  let g : TopoGraph := ⟨adj⟩
  let accepted := decide (pre g)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    return verdict id accepted (if accepted then some (decide (supplied g p)) else none)
  pure (verdict id accepted (if accepted then some (decide (post g result)) else none))

end DiffTest

/-- Interpret a shard through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
