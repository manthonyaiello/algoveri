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
  have h1 : a ++ v :: b ≠ [] := by cases a <;> simp
  have h2 : a ++ [v] ≠ [] := by cases a <;> simp
  constructor
  · intro h
    have hh := List.isChain_split.mp h.2
    exact ⟨⟨h2, hh.1⟩, ⟨by simp, hh.2⟩⟩
  · rintro ⟨ha, hb⟩
    exact ⟨h1, List.isChain_split.mpr ⟨ha.2, hb.2⟩⟩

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
    exact initial (p.head hne) (by cases p with
      | nil => exact (hne rfl).elim
      | cons u us => rfl)

/-- Distinct in-range vertices bound a list's length by the graph size. -/
theorem nodup_bound (n : Nat) (p : List Nat) (hn : p.Nodup)
    (hr : ∀ v ∈ p, v < n) : p.length ≤ n := by
  have hs : p.toFinset ⊆ Finset.range n := by
    simpa only [Finset.subset_iff, List.mem_toFinset, Finset.mem_range] using hr
  simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hs

/-- A shortest-distance witness has a bounded attaining representative. -/
theorem shortest_witness (g : WeightedGraph) (wf : g.well_formed)
    (start target : Nat) (hs : start < g.size) (d : Int)
    (shortest : g.is_shortest_dist start target d) :
    ∃ p ∈ walks g (g.size + 1),
      p.head? = some start ∧ p.getLast? = some target ∧ cost g p = d := by
  classical
  let A := fun p => path g p ∧ p.head? = some start ∧
    p.getLast? = some target ∧ cost g p = d
  obtain ⟨p, hp, hps, hpt, hpw⟩ := shortest.1
  have hap : A p := ⟨(path_equiv g p).mpr hp, hps, hpt,
    ((cost_equiv g wf p ((path_equiv g p).mpr hp) d).mp hpw).symm⟩
  have hex : ∃ k, ∃ p, p.length = k ∧ A p := ⟨p.length, p, rfl, hap⟩
  obtain ⟨q, hlen, hq⟩ := Nat.find_spec hex
  have minimal : ∀ r, A r → q.length ≤ r.length := by
    intro r hr
    rw [hlen]
    exact Nat.find_min' hex ⟨r, rfl, hr⟩
  have nd : q.Nodup := by
    by_contra hnd
    obtain ⟨a, v, b, c, he⟩ := duplicate_split q hnd
    subst q
    have paths := splice_paths g a b c v hq.1
    have endpoints :
        (a ++ v :: c).head? = some start ∧
        (a ++ v :: c).getLast? = some target ∧
        (a ++ v :: b ++ v :: b ++ v :: c).head? = some start ∧
        (a ++ v :: b ++ v :: b ++ v :: c).getLast? = some target := by
      have hs := hq.2.1
      have ht := hq.2.2.1
      constructor
      · cases a <;> simpa using hs
      constructor
      · simpa only [List.getLast?_append_cons] using ht
      constructor
      · cases a <;> simpa using hs
      · simpa only [List.getLast?_append_cons] using ht
    have lower1 := shortest.2 (a ++ v :: c) (cost g (a ++ v :: c))
      ((path_equiv g _).mp paths.1) endpoints.1 endpoints.2.1
      ((cost_equiv g wf _ paths.1 _).mpr rfl)
    have lower2 := shortest.2 (a ++ v :: b ++ v :: b ++ v :: c)
      (cost g (a ++ v :: b ++ v :: b ++ v :: c))
      ((path_equiv g _).mp paths.2.2) endpoints.2.2.1 endpoints.2.2.2
      ((cost_equiv g wf _ paths.2.2 _).mpr rfl)
    have cut := splice_cost g a b c v
    have double := splice_double_cost g a b c v
    have weight : cost g (a ++ v :: c) = d := by
      have original := hq.2.2.2
      omega
    have hm := minimal (a ++ v :: c) ⟨paths.1, endpoints.1, endpoints.2.1, weight⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hm
    omega
  have range : ∀ v ∈ q, v < g.size :=
    path_vertices g wf q hq.1 (by simp [hq.2.1, hs])
  refine ⟨q, (walks_mem g _ q).mpr ⟨hq.1, ?_, range⟩, hq.2⟩
  exact (nodup_bound g.size q nd range).trans (Nat.le_succ _)

/-- Every negative closed walk contains a bounded negative closed walk. -/
theorem negative_witness (g : WeightedGraph) (wf : g.well_formed)
    (negative : g.has_negative_cycle) :
    ∃ p ∈ walks g (g.size + 1),
      1 < p.length ∧ p.head? = p.getLast? ∧ cost g p < 0 := by
  classical
  let A := fun p => path g p ∧ 1 < p.length ∧
    p.head? = p.getLast? ∧ cost g p < 0
  obtain ⟨p, w, hp, hlen, hclosed, hpw, hw⟩ := negative
  have hap : A p := ⟨(path_equiv g p).mpr hp, hlen, hclosed, by
    have he := (cost_equiv g wf p ((path_equiv g p).mpr hp) w).mp hpw
    omega⟩
  have hex : ∃ k, ∃ p, p.length = k ∧ A p := ⟨p.length, p, rfl, hap⟩
  obtain ⟨q, hlen, hq⟩ := Nat.find_spec hex
  have minimal : ∀ r, A r → q.length ≤ r.length := by
    intro r hr
    rw [hlen]
    exact Nat.find_min' hex ⟨r, rfl, hr⟩
  obtain ⟨u, us, rfl⟩ : ∃ u us, q = u :: us := List.exists_cons_of_ne_nil hq.1.1
  have nd : us.Nodup := by
    by_contra hnd
    obtain ⟨a, v, b, c, he⟩ := duplicate_split us hnd
    subst us
    have paths := splice_paths g (u :: a) b c v hq.1
    have cut := splice_cost g (u :: a) b c v
    have closed : (u :: a ++ v :: c).head? = (u :: a ++ v :: c).getLast? := by
      have hc : ((u :: a) ++ v :: b ++ v :: c).head? =
          ((u :: a) ++ v :: b ++ v :: c).getLast? := hq.2.2.1
      change some u = ((u :: a) ++ v :: c).getLast?
      change some u = ((u :: a) ++ v :: b ++ v :: c).getLast? at hc
      simpa only [List.getLast?_append_cons] using hc
    by_cases hneg : cost g (v :: b ++ [v]) < 0
    · have hc : (v :: b ++ [v]).head? = (v :: b ++ [v]).getLast? := by
        change some v = ((v :: b) ++ v :: []).getLast?
        rw [List.getLast?_append_cons]
        rfl
      have hm := minimal (v :: b ++ [v]) ⟨paths.2.1, by simp, hc, hneg⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hm
      omega
    · have wr : cost g (u :: a ++ v :: c) < 0 := by
        have original := hq.2.2.2
        simp only [List.cons_append, List.append_assoc] at cut original hneg ⊢
        omega
      have hm := minimal (u :: a ++ v :: c) ⟨paths.1, by simp, closed, wr⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hm
      omega
  have hu : u < g.size := by
    cases us with
    | nil => simp [A] at hq
    | cons v vs =>
      have he : edge g u v ∧ (v :: vs).IsChain (edge g) := by
        simpa [List.isChain_cons_cons] using hq.1.2
      exact he.1.1
  have range : ∀ v ∈ u :: us, v < g.size :=
    path_vertices g wf _ hq.1 (by simpa using hu)
  have bound := nodup_bound g.size us nd (fun v hv => range v (by simp [hv]))
  refine ⟨u :: us, (walks_mem g _ _).mpr ⟨hq.1, ?_, range⟩, hq.2⟩
  simpa using Nat.succ_le_succ bound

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

/-- Appending one stored edge preserves validity and adds exactly its weight. -/
theorem extend_path (g : WeightedGraph) (p : List Nat) (u v : Nat)
    (hp : path g p) (hlast : p.getLast? = some u) (he : edge g u v) :
    path g (p ++ [v]) ∧ cost g (p ++ [v]) = cost g p + edgeWeight g u v := by
  induction p using List.reverseRecOn with
  | nil => simp [path] at hp
  | append_singleton a t ih =>
    have ht : t = u := Option.some.inj (by
      rw [List.getLast?_append_cons] at hlast
      exact hlast)
    subst t
    have lastEdge : path g [u, v] := ⟨by simp, by simpa using he⟩
    constructor
    · simpa [List.append_assoc] using (path_split g a [v] u).mpr ⟨hp, lastEdge⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append, cost,
        add_zero] using cost_split g a [v] u

/-- Every nonempty list has an explicit final vertex. -/
theorem last_exists (p : List Nat) (hp : p ≠ []) : ∃ a u, p = a ++ [u] := by
  induction p using List.reverseRecOn with
  | nil => exact (hp rfl).elim
  | append_singleton a u ih => exact ⟨a, u, rfl⟩

/-- Finite attaining witnesses and their one-edge extensions bound every original walk. -/
theorem below_all (g : WeightedGraph) (wf : g.well_formed) (start : Nat)
    (hs : start < g.size) (ds : List (Option Int)) (h : somePost g start ds)
    (p : List Nat) (hp : path g p) (hstart : p.head? = some start) : below g ds p := by
  induction p using List.reverseRecOn with
  | nil => simp [path] at hp
  | append_singleton ps v ih =>
    by_cases hnil : ps = []
    · subst ps
      have hv : v = start := Option.some.inj hstart
      subst v
      apply h.2.2 [start] ((walks_mem g _ _).mpr ⟨hp, by simp, by simp [hs]⟩) rfl
    · obtain ⟨qs, u, rfl⟩ := last_exists ps hnil
      have parts := (path_split g qs [v] u).mp (by simpa [List.append_assoc] using hp)
      have he : edge g u v := by simpa [path, List.isChain_cons_cons] using parts.2
      have hpstart : (qs ++ [u]).head? = some start := by
        cases qs <;> simpa using hstart
      have hb := ih parts.1 hpstart
      simp only [below, List.getLast?_append_cons] at hb
      change (match ds.getD u none with
        | none => False
        | some du => du ≤ cost g (qs ++ [u])) at hb
      obtain ⟨du, hdu, hcost⟩ : ∃ du, ds.getD u none = some du ∧
          du ≤ cost g (qs ++ [u]) := by
        cases hd : ds.getD u none with
        | none => simp only [hd] at hb
        | some d => exact ⟨d, rfl, by simpa only [hd] using hb⟩
      have ha := h.2.1 ⟨u, he.1⟩
      obtain ⟨r, hr, hrs, hru, hrw⟩ : ∃ r ∈ walks g (g.size + 1),
          r.head? = some start ∧ r.getLast? = some u ∧ cost g r = du := by
        simpa only [attains, hdu] using ha
      have ext := extend_path g r u v (walks_mem g _ r |>.mp hr).1 hru he
      have rs : (r ++ [v]).head? = some start := by
        cases r with
        | nil => simp [walks_mem, path] at hr
        | cons x xs => exact hrs
      have re : r ++ [v] ∈ walks g (g.size + 2) :=
        (walks_mem g _ _).mpr ⟨ext.1, by
          have bound := (walks_mem g _ r).mp hr |>.2.1
          simp only [List.length_append, List.length_singleton]
          omega, path_vertices g wf _ ext.1 (by simp [rs, hs])⟩
      have rb := h.2.2 (r ++ [v]) re rs
      simp only [below, List.getLast?_append_cons] at rb
      change (match ds.getD v none with
        | none => False
        | some dv => dv ≤ cost g (r ++ [v])) at rb
      have pv := extend_path g (qs ++ [u]) u v parts.1 (by rw [List.getLast?_append_cons]; rfl) he
      cases hdv : ds.getD v none with
      | none => simp only [hdv] at rb
      | some dv =>
        have rdv : dv ≤ cost g (r ++ [v]) := by
          simpa only [hdv] using rb
        have answer : dv ≤ cost g ((qs ++ [u]) ++ [v]) := by
          rw [ext.2, hrw] at rdv
          rw [pv.2]
          omega
        simp only [below, List.getLast?_append_cons]
        change (match ds.getD v none with
          | none => False
          | some d => d ≤ cost g ((qs ++ [u]) ++ [v]))
        simpa only [hdv] using answer

/-- The finite distance-vector predicate is equivalent to the original path contract. -/
theorem somePost_equiv (g : WeightedGraph) (start : Nat) (ds : List (Option Int))
    (h : bellman_ford_precond g start) :
    somePost g start ds ↔ bellman_ford_postcond g start (some ds) h := by
  constructor
  · intro hf
    refine ⟨hf.1, ?_⟩
    intro v hv
    cases hd : ds.getD v none with
    | none =>
      rintro ⟨p, hp, hps, hpt⟩
      have hb := below_all g h.1 start h.2.1 ds hf p ((path_equiv g p).mpr hp) hps
      simpa only [below, hpt, hd] using hb
    | some d =>
      have ha := hf.2.1 ⟨v, hv⟩
      obtain ⟨p, hp, hps, hpt, hpw⟩ : ∃ p ∈ walks g (g.size + 1),
          p.head? = some start ∧ p.getLast? = some v ∧ cost g p = d := by
        simpa only [attains, hd] using ha
      refine ⟨⟨p, (path_equiv g p).mp ((walks_mem g _ p).mp hp).1, hps, hpt,
        (cost_equiv g h.1 p ((walks_mem g _ p).mp hp).1 d).mpr hpw.symm⟩, ?_⟩
      intro q w hq hqs hqt hqw
      have hpath := (path_equiv g q).mpr hq
      have hb := below_all g h.1 start h.2.1 ds hf q hpath hqs
      have hw := (cost_equiv g h.1 q hpath w).mp hqw
      simpa only [below, hqt, hd, ← hw] using hb
  · rintro ⟨hlen, original⟩
    refine ⟨hlen, ?_, ?_⟩
    · intro v
      have ho := original v.val v.isLt
      cases hd : ds.getD v.val none with
      | none => trivial
      | some d =>
        exact shortest_witness g h.1 start v h.2.1 d (by simpa only [hd] using ho)
    · intro p hp hps
      have pathp := ((walks_mem g _ p).mp hp).1
      obtain ⟨a, v, he⟩ := last_exists p pathp.1
      have last : p.getLast? = some v := by rw [he, List.getLast?_append_cons]; rfl
      have vr : v < g.size := ((walks_mem g _ p).mp hp).2.2 v (by simp [he])
      have ho := original v vr
      cases hd : ds.getD v none with
      | none =>
        have hn : ¬∃ q, g.is_path q ∧ q.head? = some start ∧ q.getLast? = some v := by
          simpa only [hd] using ho
        exact (hn ⟨p, (path_equiv g p).mp pathp, hps, last⟩).elim
      | some d =>
        have shortest : g.is_shortest_dist start v d := by simpa only [hd] using ho
        have bound := shortest.2 p (cost g p) ((path_equiv g p).mp pathp) hps last
          ((cost_equiv g h.1 p pathp _).mpr rfl)
        simpa only [below, last, hd] using bound

/-- The finite cycle predicate is equivalent to the original negative-cycle predicate. -/
theorem nonePost_equiv (g : WeightedGraph) (wf : g.well_formed) :
    nonePost g ↔ g.has_negative_cycle := by
  constructor
  · rintro ⟨p, hp, hlen, hclosed, hw⟩
    have hpath := ((walks_mem g _ p).mp hp).1
    exact ⟨p, cost g p, (path_equiv g p).mp hpath, hlen, hclosed,
      (cost_equiv g wf p hpath _).mpr rfl, hw⟩
  · exact negative_witness g wf

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem result_equiv (g : WeightedGraph) (start : Nat)
    (result : Option (List (Option Int))) (h : bellman_ford_precond g start)
    :
    post g start result ↔ bellman_ford_postcond g start result h := by
  cases result with
  | none => exact nonePost_equiv g h.1
  | some ds => exact somePost_equiv g start ds h

/-- Select automatic witnesses or supply one concrete Skolem certificate. -/
inductive Certificate where
  /-- Let the witness body search for its own certificate. -/
  | automatic
  /-- Supply an attaining path for the specified result vertex. -/
  | attaining (vertex : Nat) (vertices : List Nat)
  /-- Supply a negative-cycle witness for an absent result. -/
  | cycle (vertices : List Nat)

/-- Decide the original witness obligations on the supplied vertex sequence. -/
def certificate (g : WeightedGraph) (start : Nat) (result : Option (List (Option Int)))
    (c : Certificate) : Prop :=
  match c, result with
  | .automatic, _ => True
  | .attaining v p, some ds => match ds.getD v none with
    | none => False
    | some d => path g p ∧ p.head? = some start ∧ p.getLast? = some v ∧ cost g p = d
  | .cycle p, none =>
    path g p ∧ 1 < p.length ∧ p.head? = p.getLast? ∧ cost g p < 0
  | _, _ => False

/-- Compute each concrete certificate obligation without searching for a replacement. -/
instance certificateDecidable (g : WeightedGraph) (start : Nat)
    (result : Option (List (Option Int))) (c : Certificate) :
    Decidable (certificate g start result c) := by
  cases c with
  | automatic => exact isTrue trivial
  | attaining v p =>
    cases result with
    | none => exact isFalse (by simp [certificate])
    | some ds =>
      cases hd : ds.getD v none <;> simp only [certificate, hd] <;> infer_instance
  | cycle p => cases result <;> simp only [certificate] <;> infer_instance

/-- Express the supplied certificate with the unchanged Lean path and weight predicates. -/
def originalCertificate (g : WeightedGraph) (start : Nat)
    (result : Option (List (Option Int))) (c : Certificate) : Prop :=
  match c, result with
  | .automatic, _ => True
  | .attaining v p, some ds => match ds.getD v none with
    | none => False
    | some d => g.is_path p ∧ p.head? = some start ∧ p.getLast? = some v ∧ g.path_has_weight p d
  | .cycle p, none => g.is_path p ∧ 1 < p.length ∧ p.head? = p.getLast? ∧
    ∃ w, g.path_has_weight p w ∧ w < 0
  | _, _ => False

/-- Negative computed weight implies the length conjunct for every vertex list. -/
theorem negative_cost_length (g : WeightedGraph) (p : List Nat) (hw : cost g p < 0) :
    1 < p.length := by
  cases p with
  | nil => simp [cost] at hw
  | cons u us =>
    cases us with
    | nil => simp [cost] at hw
    | cons v vs => simp

/-- Each finite certificate decision agrees with the original witness predicates. -/
theorem certificate_equiv (g : WeightedGraph) (wf : g.well_formed) (start : Nat)
    (result : Option (List (Option Int))) (c : Certificate) :
    certificate g start result c ↔ originalCertificate g start result c := by
  cases c with
  | automatic => rfl
  | attaining v p =>
    cases result with
    | none => rfl
    | some ds =>
      cases hd : ds.getD v none with
      | none => simp only [certificate, originalCertificate, hd]
      | some d =>
        simp only [certificate, originalCertificate, hd]
        constructor
        · rintro ⟨hp, hs, he, hw⟩
          exact ⟨(path_equiv g p).mp hp, hs, he, (cost_equiv g wf p hp d).mpr hw.symm⟩
        · rintro ⟨hp, hs, he, hw⟩
          have hpath := (path_equiv g p).mpr hp
          exact ⟨hpath, hs, he, ((cost_equiv g wf p hpath d).mp hw).symm⟩
  | cycle p =>
    cases result with
    | some ds => rfl
    | none =>
      constructor
      · rintro ⟨hp, _, he, hw⟩
        exact ⟨(path_equiv g p).mp hp, negative_cost_length g p hw, he,
          cost g p, (cost_equiv g wf p hp _).mpr rfl, hw⟩
      · rintro ⟨hp, hl, he, w, hw, hn⟩
        have hpath := (path_equiv g p).mpr hp
        have weight := (cost_equiv g wf p hpath w).mp hw
        exact ⟨hpath, hl, he, by omega⟩

/-- Preserve the original result contract and the concrete supplied witness obligations. -/
theorem post_equiv (g : WeightedGraph) (start : Nat)
    (result : Option (List (Option Int))) (h : bellman_ford_precond g start)
    (c : Certificate := .automatic) :
    (post g start result ∧ certificate g start result c) ↔
      (bellman_ford_postcond g start result h ∧ originalCertificate g start result c) :=
  and_congr (result_equiv g start result h) (certificate_equiv g h.1 start result c)

#print axioms pre_equiv
#print axioms post_equiv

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

/-- Decode a supplied certificate while preserving all vertices and empty sequences. -/
def decodeCertificate (j : Lean.Json) : Except String Certificate := do
  let kind ← (← j.getObjVal? "kind").getStr?
  let vertices ← (← (← j.getObjVal? "path").getArr?).toList.mapM natural
  match kind with
  | "path" => return .attaining (← natural (← j.getObjVal? "vertex")) vertices
  | "cycle" => return .cycle vertices
  | _ => throw "unknown certificate kind"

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
  let supplied ← match j.getObjVal? "certificate" with
    | .ok value => decodeCertificate value
    | .error _ => pure Certificate.automatic
  let accepted := decide (pre g start)
  return verdict id accepted
    (if accepted then some (decide (post g start result ∧ certificate g start result supplied)) else none)

end DiffTest

/-- Interpret each graph candidate within the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
