/-! Finite relation certificates for the unchanged directed-cycle specification. -/

namespace DiffTest

/-- Quantify over the finite source vertices and their stored destinations. -/
def pre (g : CycleGraph) : Prop :=
  ∀ u : Fin g.adj.size, ∀ v ∈ g.adj.getD u #[], v < g.adj.size

/-- Decide the finite graph well-formedness predicate. -/
instance preDecidable (g : CycleGraph) : Decidable (pre g) :=
  inferInstanceAs (Decidable (∀ u : Fin g.adj.size,
    ∀ v ∈ g.adj.getD u #[], v < g.adj.size))

/-- A finite irreflexive transitive relation containing every graph edge. -/
def certificate (g : CycleGraph) (r : Fin g.adj.size → Fin g.adj.size → Bool) : Prop :=
  (∀ u, r u u = false) ∧
  (∀ u v w, r u v = true → r v w = true → r u w = true) ∧
  (∀ u v : Fin g.adj.size, g.has_edge u v → r u v = true)

/-- Decide existence of a finite acyclicity certificate. -/
def acyclic (g : CycleGraph) : Prop :=
  ∃ r : Fin g.adj.size → Fin g.adj.size → Bool, certificate g r

/-- Enumerate finite relation tables and their finite obligations. -/
instance acyclicDecidable (g : CycleGraph) : Decidable (acyclic g) := by
  unfold acyclic certificate CycleGraph.has_edge
  infer_instance

/-- Match the candidate Boolean to the finite cycle decision. -/
def post (g : CycleGraph) (result : Bool) : Prop := (result = true ↔ ¬ acyclic g)

/-- Decide the finite candidate predicate. -/
instance postDecidable (g : CycleGraph) (result : Bool) : Decidable (post g result) :=
  inferInstanceAs (Decidable (result = true ↔ ¬ acyclic g))

/-- The finite input predicate is equivalent to the original. -/
theorem pre_equiv (g : CycleGraph) : pre g ↔ has_cycle_precond g := by
  constructor
  · intro h u hu
    exact h ⟨u, hu⟩
  · intro h u
    exact h u u.isLt

/-- Indexed path edges agree with the standard list-chain predicate. -/
theorem chain_equiv (g : CycleGraph) (p : List Nat) :
    (∀ i, i + 1 < p.length → g.has_edge (p.getD i 0) (p.getD (i + 1) 0)) ↔
      p.IsChain g.has_edge := by
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h 0 (by simp)
        · intro i hi
          simpa using h (i + 1) (by simpa using Nat.succ_lt_succ hi)
      · rintro ⟨hab, h⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ i => simpa using h i (by simpa using hi)

/-- A positive closed original path is a nonreflexive-length reachability witness. -/
theorem cycle_reach (g : CycleGraph) :
    g.graph_has_cycle ↔ ∃ u, Relation.TransGen g.has_edge u u := by
  constructor
  · rintro ⟨p, hp, hlen, hclose⟩
    cases p with
    | nil => simp at hlen
    | cons a tail =>
      cases tail with
      | nil => simp at hlen
      | cons b rest =>
        have hc := (chain_equiv g (a :: b :: rest)).mp hp.2
        obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hc
        have he : (b :: rest).getLast (by simp) = a := by
          simpa [List.getLast?_eq_some_getLast] using hclose.symm
        exact ⟨a, Relation.TransGen.head' hab
          (List.relationReflTransGen_of_exists_isChain_cons rest htail he)⟩
  · rintro ⟨a, h⟩
    obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp h
    obtain ⟨tail, hc, he⟩ := List.exists_isChain_cons_of_relationReflTransGen hba
    refine ⟨a :: b :: tail, ⟨by simp, ?_⟩, by simp, ?_⟩
    · exact (chain_equiv g _).mpr (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
    · simpa [List.getLast?_eq_some_getLast] using congrArg some he.symm

/-- Well-formed reachability has endpoints inside the finite vertex domain. -/
theorem reach_bounds (g : CycleGraph) (hg : has_cycle_precond g)
    {u v : Nat} (h : Relation.TransGen g.has_edge u v) :
    u < g.adj.size ∧ v < g.adj.size := by
  induction h with
  | single h => exact ⟨h.1, hg _ h.1 _ h.2⟩
  | tail _ h ih => exact ⟨ih.1, hg _ h.1 _ h.2⟩

/-- Any transitive edge extension contains the graph's reachability relation. -/
theorem certificate_reach (g : CycleGraph) (hg : has_cycle_precond g)
    (r : Fin g.adj.size → Fin g.adj.size → Bool) (hr : certificate g r)
    {u v : Nat} (h : Relation.TransGen g.has_edge u v) :
    ∀ hu hv, r ⟨u, hu⟩ ⟨v, hv⟩ = true := by
  induction h with
  | single h => intro hu hv; exact hr.2.2 _ _ h
  | tail huv hvw ih =>
    intro hu hw
    exact hr.2.1 _ _ _ (ih hu (reach_bounds g hg huv).2)
      (hr.2.2 _ _ hvw)

/-- Finite relation certificates characterize absence of arbitrary closed paths. -/
theorem acyclic_equiv (g : CycleGraph) (hg : has_cycle_precond g) :
    acyclic g ↔ ¬ g.graph_has_cycle := by
  classical
  constructor
  · rintro ⟨r, hr⟩ hc
    obtain ⟨u, hu⟩ := (cycle_reach g).mp hc
    have hb := (reach_bounds g hg hu).1
    have ht := certificate_reach g hg r hr hu hb hb
    rw [hr.1] at ht
    contradiction
  · intro hn
    refine ⟨fun u v => decide (Relation.TransGen g.has_edge u.val v.val), ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u
      simp only [decide_eq_false_iff_not]
      intro hu
      exact hn ((cycle_reach g).mpr ⟨u.val, hu⟩)
    · intro u v w huv hvw
      exact decide_eq_true (Relation.TransGen.trans (of_decide_eq_true huv) (of_decide_eq_true hvw))
    · intro u v huv
      exact decide_eq_true (Relation.TransGen.single huv)

/-- The finite Boolean decision is equivalent to the unchanged original Post. -/
theorem scalar_post_equiv (g : CycleGraph) (result : Bool) (hg : has_cycle_precond g) :
    post g result ↔ has_cycle_postcond g result hg := by
  rw [post, acyclic_equiv g hg]
  simp [has_cycle_postcond]

/-- Decide a stored adjacency step in a supplied path. -/
instance suppliedEdgeDecidable (g : CycleGraph) (u v : Nat) : Decidable (g.has_edge u v) :=
  inferInstanceAs (Decidable (u < g.adj.size ∧ v ∈ g.adj.getD u #[]))

/-- Instantiate the original cycle existential with a supplied vertex list. -/
def supplied (g : CycleGraph) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain g.has_edge ∧ p.length > 1 ∧ p.head? = p.getLast?

/-- Decide every supplied cycle clause over the finite list. -/
instance suppliedDecidable (g : CycleGraph) (p : List Nat) : Decidable (supplied g p) := by
  unfold supplied
  infer_instance

/-- Supplied cycle decisions equal the unchanged original cycle predicate. -/
theorem supplied_equiv (g : CycleGraph) (p : List Nat) : supplied g p ↔ g.is_cycle p := by
  simp only [supplied, CycleGraph.is_cycle, CycleGraph.is_path, chain_equiv, List.length_pos_iff, and_assoc]

/-- Audit the supplied-certificate bridge alongside the scalar equivalence. -/
theorem post_equiv (g : CycleGraph) (result : Bool) (hg : has_cycle_precond g) :
    post g result ↔ has_cycle_postcond g result hg := by
  exact And.left ⟨scalar_post_equiv g result hg, supplied_equiv g []⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one adjacency list and Boolean candidate and decide both predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let rows ← (← input.getObjVal? "adj").getArr?
  let adj ← rows.mapM fun row => do
    (← row.getArr?).mapM natural
  let result ← (← j.getObjVal? "candidate").getBool?
  let g : CycleGraph := ⟨adj⟩
  let accepted := decide (pre g)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    return verdict id accepted (if accepted then some (decide (supplied g p)) else none)
  pure (verdict id accepted (if accepted then some (decide (post g result)) else none))

end DiffTest

/-- Interpret the finite directed-graph judge with case-local exception handling. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
