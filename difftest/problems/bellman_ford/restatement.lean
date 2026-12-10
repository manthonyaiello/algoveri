/-! Finite weighted-walk decisions for the original graph contracts. -/

namespace DiffTest

/-- Enumerate precisely the stored outgoing entries. -/
def row (g : WeightedGraph) (u : Nat) : List (Nat × Int) :=
  (g.adj.getD u #[]).toList

/-- Express the original input predicate using finite vertex and entry quantifiers. -/
def pre (g : WeightedGraph) (start : Nat) : Prop :=
  g.size ≤ 100000 ∧ start < g.size ∧
  ∀ u : Fin g.size,
    (∀ p ∈ row g u, p.1 < g.size) ∧
    (∀ p ∈ row g u, ∀ q ∈ row g u, p.1 = q.1 → p = q) ∧
    (∀ p ∈ row g u, -100000 ≤ p.2 ∧ p.2 ≤ 100000)

/-- Decide all finite input checks. -/
instance preDecidable (g : WeightedGraph) (start : Nat) : Decidable (pre g start) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ : Fin g.size, _))

/-- The finite input checks preserve the unchanged original precondition. -/
theorem pre_equiv (g : WeightedGraph) (start : Nat) :
    pre g start ↔ bellman_ford_precond g start := by
  constructor
  · rintro ⟨hn, hs, rows⟩
    refine ⟨?_, hs, hn, ?_⟩
    · intro u hu
      have h := rows ⟨u, hu⟩
      refine ⟨?_, ?_⟩
      · intro p hp
        exact h.1 p (by simpa [row] using hp)
      · intro p q hp hq he
        exact h.2.1 p (by simpa [row] using hp) q (by simpa [row] using hq) he
    · rintro u v w ⟨hu, p, hp, hv, hw⟩
      have h := (rows ⟨u, hu⟩).2.2 p (by simpa [row] using hp)
      simpa [hw] using h
  · rintro ⟨wf, hs, hn, bounds⟩
    refine ⟨hn, hs, fun u => ?_⟩
    have h := wf u.val u.isLt
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact h.1 p (by simpa [row] using hp)
    · intro p hp q hq he
      exact h.2 p q (by simpa [row] using hp) (by simpa [row] using hq) he
    · intro p hp
      exact bounds u p.1 p.2 ⟨u.isLt, p, by simpa [row] using hp, rfl, rfl⟩

/-- Decide whether an edge with the specified endpoints is stored. -/
def edge (g : WeightedGraph) (u v : Nat) : Prop :=
  u < g.size ∧ ∃ p ∈ row g u, p.1 = v

/-- Decide edge existence by searching the stored row. -/
instance edgeDecidable (g : WeightedGraph) (u v : Nat) : Decidable (edge g u v) :=
  inferInstanceAs (Decidable (_ ∧ ∃ p ∈ row g u, _))

/-- Finite edge existence eliminates the original integer weight quantifier. -/
theorem edge_equiv (g : WeightedGraph) (u v : Nat) :
    edge g u v ↔ ∃ w, g.has_edge u v w := by
  constructor
  · rintro ⟨hu, p, hp, hv⟩
    exact ⟨p.2, hu, p, by simpa [row] using hp, hv, rfl⟩
  · rintro ⟨w, hu, p, hp, hv, _⟩
    exact ⟨hu, p, by simpa [row] using hp, hv⟩

/-- Look up a target's stored weight, using zero when it is absent. -/
def lookup (v : Nat) : List (Nat × Int) → Int
  | [] => 0
  | p :: ps => if p.1 = v then p.2 else lookup v ps

/-- Unique targets make the finite lookup agree with any matching stored entry. -/
theorem lookup_eq (v : Nat) (ps : List (Nat × Int)) (p : Nat × Int)
    (hp : p ∈ ps) (hv : p.1 = v)
    (unique : ∀ q ∈ ps, q.1 = v → q = p) : lookup v ps = p.2 := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    by_cases hq : q.1 = v
    · rw [lookup, if_pos hq]
      exact congrArg Prod.snd (unique q (by simp) hq)
    · have hmem : p ∈ qs := by
        rcases List.mem_cons.mp hp with he | hm
        · subst q
          exact (hq hv).elim
        · exact hm
      simp only [lookup, if_neg hq]
      exact ih hmem (fun r hr he => unique r (by simp [hr]) he)

/-- Interpret a stored edge weight as a mathematical integer. -/
def edgeWeight (g : WeightedGraph) (u v : Nat) : Int := lookup v (row g u)

/-- Every original edge has exactly the finite lookup's weight. -/
theorem edgeWeight_eq (g : WeightedGraph) (wf : g.well_formed)
    (u v : Nat) (w : Int) (he : g.has_edge u v w) : edgeWeight g u v = w := by
  rcases he with ⟨hu, p, hp, hv, hw⟩
  have h := lookup_eq v (row g u) p (by simpa [row] using hp) hv ?_
  · exact h.trans hw
  · intro q hq hqv
    exact (wf u hu).2 q p (by simpa [row] using hq) hp (hqv.trans hv.symm)

/-- Compute the mathematical weight of a finite vertex list. -/
def cost (g : WeightedGraph) : List Nat → Int
  | [] | [_] => 0
  | u :: v :: rest => edgeWeight g u v + cost g (v :: rest)

/-- Decide nonemptiness and all consecutive edges of a vertex list. -/
def path (g : WeightedGraph) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain (edge g)

/-- Decide a finite path by inspecting its consecutive pairs. -/
instance pathDecidable (g : WeightedGraph) (p : List Nat) : Decidable (path g p) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The finite path predicate is the original recursive path predicate. -/
theorem path_equiv (g : WeightedGraph) (p : List Nat) : path g p ↔ g.is_path p := by
  induction p using List.twoStepInduction with
  | nil => simp [path, WeightedGraph.is_path]
  | singleton u => simp [path, WeightedGraph.is_path]
  | cons_cons u v rest ih ihcons =>
    simpa [path, List.isChain_cons_cons, WeightedGraph.is_path] using
      and_congr (edge_equiv g u v) (ihcons v)

/-- A valid path's original relational weight is the computed weight. -/
theorem cost_equiv (g : WeightedGraph) (wf : g.well_formed) (p : List Nat)
    (hp : path g p) (w : Int) : g.path_has_weight p w ↔ w = cost g p := by
  induction p using List.twoStepInduction generalizing w with
  | nil => simp [path] at hp
  | singleton u => simp [WeightedGraph.path_has_weight, cost]
  | cons_cons u v rest ih ihcons =>
    have hc : edge g u v ∧ (v :: rest).IsChain (edge g) := by
      simpa [List.isChain_cons] using hp.2
    have ep : edge g u v := hc.1
    have tail : path g (v :: rest) := ⟨by simp, hp.2.tail⟩
    constructor
    · rintro ⟨we, wr, he, hr, hw⟩
      rw [ihcons v tail wr] at hr
      rw [← edgeWeight_eq g wf u v we he, hr] at hw
      exact hw
    · intro hw
      obtain ⟨we, he⟩ := (edge_equiv g u v).mp ep
      refine ⟨we, cost g (v :: rest), he, (ihcons v tail _).mpr rfl, ?_⟩
      simpa [cost, edgeWeight_eq g wf u v we he] using hw

/-- Enumerate all vertex lists up to the supplied length. -/
def words (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => [] :: (List.range n).flatMap (fun v => (words n k).map (v :: ·))

/-- Keep every valid walk within the finite length budget. -/
def walks (g : WeightedGraph) (k : Nat) : List (List Nat) :=
  (words g.size k).filter (fun p => decide (path g p))

/-- Word enumeration is exact for the finite vertex alphabet and length budget. -/
theorem words_mem (n k : Nat) (p : List Nat) :
    p ∈ words n k ↔ p.length ≤ k ∧ ∀ v ∈ p, v < n := by
  induction k generalizing p with
  | zero => cases p <;> simp [words]
  | succ k ih =>
    cases p with
    | nil => simp [words]
    | cons v vs =>
      simp [words, List.mem_flatMap, ih, Nat.succ_le_succ_iff]
      aesop

/-- Finite walk membership preserves validity, length and the vertex range. -/
theorem walks_mem (g : WeightedGraph) (k : Nat) (p : List Nat) :
    p ∈ walks g k ↔ path g p ∧ p.length ≤ k ∧ ∀ v ∈ p, v < g.size := by
  simp only [walks, List.mem_filter, decide_eq_true_eq, words_mem]
  tauto

/-- Split a path at a shared vertex without dropping an edge. -/
theorem path_split (g : WeightedGraph) (a b : List Nat) (v : Nat) :
    path g (a ++ v :: b) ↔ path g (a ++ [v]) ∧ path g (v :: b) := by
  simp [path, List.isChain_split]

/-- Splitting at a shared vertex partitions the mathematical weight. -/
theorem cost_split (g : WeightedGraph) (a b : List Nat) (v : Nat) :
    cost g (a ++ v :: b) = cost g (a ++ [v]) + cost g (v :: b) := by
  induction a with
  | nil => simp [cost]
  | cons u us ih =>
    cases us with
    | nil => simp [cost]
    | cons t ts => simpa [cost, add_assoc] using congrArg (edgeWeight g u t + ·) ih

/-- Every repeated vertex has an explicit two-occurrence decomposition. -/
theorem duplicate_split (p : List Nat) (h : ¬p.Nodup) :
    ∃ a v b c, p = a ++ v :: b ++ v :: c := by
  induction p with
  | nil => simp at h
  | cons u us ih =>
    by_cases hm : u ∈ us
    · obtain ⟨b, c, he⟩ := List.mem_iff_append.mp hm
      exact ⟨[], u, b, c, by simp [he]⟩
    · have hn : ¬us.Nodup := by simpa [List.nodup_cons, hm] using h
      obtain ⟨a, v, b, c, he⟩ := ih hn
      exact ⟨u :: a, v, b, c, by simp [he]⟩

/-- A repeated segment can be removed or duplicated while preserving path validity. -/
theorem splice_paths (g : WeightedGraph) (a b c : List Nat) (v : Nat)
    (hp : path g (a ++ v :: b ++ v :: c)) :
    path g (a ++ v :: c) ∧ path g (v :: b ++ [v]) ∧
    path g (a ++ v :: b ++ v :: b ++ v :: c) := by
  have h1 := (path_split g a (b ++ v :: c) v).mp (by simpa [List.append_assoc] using hp)
  have h2 := (path_split g (v :: b) c v).mp (by simpa using h1.2)
  refine ⟨(path_split g a c v).mpr ⟨h1.1, h2.2⟩, h2.1, ?_⟩
  have h3 := (path_split g (v :: b) (b ++ v :: c) v).mpr ⟨h2.1, h1.2⟩
  simpa [List.append_assoc] using
    (path_split g a (b ++ v :: b ++ v :: c) v).mpr ⟨h1.1, by simpa using h3⟩

/-- Removing a repeated segment subtracts precisely the corresponding closed-walk weight. -/
theorem splice_cost (g : WeightedGraph) (a b c : List Nat) (v : Nat) :
    cost g (a ++ v :: b ++ v :: c) =
      cost g (a ++ v :: c) + cost g (v :: b ++ [v]) := by
  have h1 := cost_split g a (b ++ v :: c) v
  have h2 := cost_split g (v :: b) c v
  have h3 := cost_split g a c v
  simp only [List.cons_append, List.append_assoc] at h1 h2 h3 ⊢
  omega

/-- Duplicating a repeated segment adds its closed-walk weight. -/
theorem splice_double_cost (g : WeightedGraph) (a b c : List Nat) (v : Nat) :
    cost g (a ++ v :: b ++ v :: b ++ v :: c) =
      cost g (a ++ v :: b ++ v :: c) + cost g (v :: b ++ [v]) := by
  simpa [List.append_assoc] using splice_cost g (a ++ v :: b) b c v

/-- Edges of a well-formed graph have in-range targets. -/
theorem edge_target (g : WeightedGraph) (wf : g.well_formed) (u v : Nat)
    (he : edge g u v) : v < g.size := by
  obtain ⟨hu, p, hp, hv⟩ := he
  simpa [hv] using (wf u hu).1 p (by simpa [row] using hp)

/-- A valid path with an in-range first vertex stays inside the graph. -/
theorem path_vertices (g : WeightedGraph) (wf : g.well_formed) (p : List Nat)
    (hp : path g p) (initial : ∀ v ∈ p.head?, v < g.size) :
    ∀ v ∈ p, v < g.size := by
  apply hp.2.induction (fun v => v < g.size)
  · intro u v he _
    exact edge_target g wf u v he
  · intro hne
    exact initial (p.head hne) (by simp)

/-- Distinct in-range vertices bound a list's length by the graph size. -/
theorem nodup_bound (n : Nat) (p : List Nat) (hn : p.Nodup)
    (hr : ∀ v ∈ p, v < n) : p.length ≤ n := by
  have hs : p.toFinset ⊆ Finset.range n := by
    simpa only [Finset.subset_iff, List.mem_toFinset, Finset.mem_range] using hr
  simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hs

/-- Check an optional distance's finite attaining witness. -/
def attains (g : WeightedGraph) (start v : Nat) (distance : Option Int) : Prop :=
  match distance with
    | none => True
    | some d => ∃ p ∈ walks g (g.size + 1), p.head? = some start ∧
        p.getLast? = some v ∧ cost g p = d

/-- Decide an optional distance's finite witness search. -/
instance attainsDecidable (g : WeightedGraph) (start v : Nat) (distance : Option Int) :
    Decidable (attains g start v distance) := by
  cases distance <;> simp only [attains] <;> infer_instance

/-- Check whether a path's endpoint has a distance bounded by its weight. -/
def below (g : WeightedGraph) (ds : List (Option Int)) (p : List Nat) : Prop :=
  match p.getLast? with
    | none => False
    | some v => match ds.getD v none with
      | none => False
      | some d => d ≤ cost g p

/-- Decide the finite endpoint and distance lookup. -/
instance belowDecidable (g : WeightedGraph) (ds : List (Option Int)) (p : List Nat) :
    Decidable (below g ds p) := by
  unfold below
  split
  · infer_instance
  · split <;> infer_instance

/-- Check finite attainments and one-edge extensions for a distance result. -/
def somePost (g : WeightedGraph) (start : Nat) (ds : List (Option Int)) : Prop :=
  ds.length = g.size ∧
  (∀ v : Fin g.size, attains g start v (ds.getD v.val none)) ∧
  (∀ p ∈ walks g (g.size + 2), p.head? = some start → below g ds p)

/-- Check for a negative closed walk within the finite cycle budget. -/
def nonePost (g : WeightedGraph) : Prop :=
  ∃ p ∈ walks g (g.size + 1),
    1 < p.length ∧ p.head? = p.getLast? ∧ cost g p < 0

/-- Compute the finite candidate predicate for both result alternatives. -/
def post (g : WeightedGraph) (start : Nat) (result : Option (List (Option Int))) : Prop :=
  match result with
  | none => nonePost g
  | some ds => somePost g start ds

/-- Decide the finite negative-cycle search. -/
instance nonePostDecidable (g : WeightedGraph) : Decidable (nonePost g) :=
  inferInstanceAs (Decidable (∃ p ∈ walks g (g.size + 1), _))

/-- Decide the finite distance-vector checks. -/
instance somePostDecidable (g : WeightedGraph) (start : Nat) (ds : List (Option Int)) :
    Decidable (somePost g start ds) := by
  unfold somePost
  infer_instance

/-- Decide either finite result alternative. -/
instance postDecidable (g : WeightedGraph) (start : Nat) (result : Option (List (Option Int))) :
    Decidable (post g start result) := by
  cases result <;> simp only [post] <;> infer_instance

/-- Relate both result alternatives after supplying their normalization proofs. -/
theorem post_equiv (g : WeightedGraph) (start : Nat)
    (result : Option (List (Option Int))) (h : bellman_ford_precond g start)
    (hSome : ∀ ds, somePost g start ds ↔ bellman_ford_postcond g start (some ds) h)
    (hNone : nonePost g ↔ g.has_negative_cycle) :
    post g start result ↔ bellman_ford_postcond g start result h := by
  cases result with
  | none => exact hNone
  | some ds => exact hSome ds

#print axioms pre_equiv
#print axioms post_equiv
#print axioms splice_cost

/-- Decode an adjacency row with exact natural targets and signed weights. -/
def decodeRow (j : Lean.Json) : Except String (Array (Nat × Int)) := do
  (← j.getArr?).mapM fun pair => do
    let fields ← pair.getArr?
    if fields.size != 2 then throw "expected an edge pair"
    return (← natural fields[0]!, ← integer fields[1]!)

/-- Decode an optional mathematical distance. -/
def decodeDistance (j : Lean.Json) : Except String (Option Int) := do
  if j == .null then return none
  return some (← integer j)

/-- Decide both predicates for one decoded graph candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let rows ← (← (← input.getObjVal? "graph").getArr?).mapM decodeRow
  let g : WeightedGraph := ⟨rows⟩
  let start ← natural (← input.getObjVal? "start")
  let candidate ← j.getObjVal? "candidate"
  let result ← if candidate == .null then pure none
    else pure (some (← (← candidate.getArr?).toList.mapM decodeDistance))
  let accepted := decide (pre g start)
  return verdict id accepted (if accepted then some (decide (post g start result)) else none)

end DiffTest

/-- Interpret each graph candidate within the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
