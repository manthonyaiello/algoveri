/-! Finite decisions for weighted graph contracts. -/

namespace DiffTest

/-- Decide edge membership by looking up the exact stored pair. -/
def edge (g : WeightedGraph) (u v : Nat) (w : Int) : Prop :=
  u < g.size ∧ (v, w) ∈ g.adj.getD u #[]

/-- Compute exact edge membership. -/
instance edgeDecidable (g : WeightedGraph) (u v : Nat) (w : Int) :
    Decidable (edge g u v w) := inferInstanceAs (Decidable (_ ∧ _))

/-- Stored pair membership agrees with the original existential edge relation. -/
theorem edge_equiv (g : WeightedGraph) (u v : Nat) (w : Int) :
    edge g u v w ↔ g.has_edge u v w := by
  simp only [edge, WeightedGraph.has_edge]
  constructor
  · rintro ⟨hu, hp⟩
    exact ⟨hu, (v, w), hp, rfl, rfl⟩
  · rintro ⟨hu, p, hp, hv, hw⟩
    exact ⟨hu, by simpa [← hv, ← hw] using hp⟩

/-- Enumerate rows and stored pairs for all original input clauses. -/
def pre (g : WeightedGraph) (start : Nat) : Prop :=
  (∀ u : Fin g.size,
    (∀ p ∈ g.adj.getD u.val #[], p.1 < g.size) ∧
    (∀ p ∈ g.adj.getD u.val #[], ∀ q ∈ g.adj.getD u.val #[],
      p.1 = q.1 → p = q)) ∧
  start < g.size ∧
  (∀ u : Fin g.size, ∀ p ∈ g.adj.getD u.val #[], p.2 ≥ 0) ∧
  g.size ≤ 100000 ∧
  (∀ u : Fin g.size, ∀ p ∈ g.adj.getD u.val #[], p.2 ≥ -100000 ∧ p.2 ≤ 100000)

/-- Compute the finite input predicate. -/
instance preDecidable (g : WeightedGraph) (start : Nat) : Decidable (pre g start) :=
  by unfold pre; infer_instance

/-- The finite precondition preserves identical repeated adjacency pairs. -/
theorem pre_equiv (g : WeightedGraph) (start : Nat) :
    pre g start ↔ dijkstra_shortest_paths_precond g start := by
  constructor
  · rintro ⟨hf, hs, hn, hz, hb⟩
    refine ⟨?_, hs, ?_, hz, ?_⟩
    · intro u hu
      exact ⟨(hf ⟨u, hu⟩).1, fun p q hp hq => (hf ⟨u, hu⟩).2 p hp q hq⟩
    · rintro u v w ⟨hu, p, hp, rfl, rfl⟩
      exact hn ⟨u, hu⟩ p hp
    · rintro u v w ⟨hu, p, hp, rfl, rfl⟩
      exact hb ⟨u, hu⟩ p hp
  · rintro ⟨hf, hs, hn, hz, hb⟩
    refine ⟨fun u => ⟨(hf u.val u.isLt).1,
      fun p hp q hq => (hf u.val u.isLt).2 p q hp hq⟩, hs, ?_, hz, ?_⟩
    · intro u p hp
      exact hn u.val p.1 p.2 ⟨u.isLt, p, hp, rfl, rfl⟩
    · intro u p hp
      exact hb u.val p.1 p.2 ⟨u.isLt, p, hp, rfl, rfl⟩

/-- Restrict a transition relation to a finite domain. -/
def restricted {α : Type} (domain : Finset α) (r : α → α → Prop) (a b : α) : Prop :=
  a ∈ domain ∧ b ∈ domain ∧ r a b

/-- Decide finite reachability by excluding every closed cut separating the endpoints. -/
def reaches {α : Type} [DecidableEq α] (domain : Finset α)
    (r : α → α → Prop) [DecidableRel r] (a b : α) : Prop :=
  ∀ s ∈ domain.powerset, a ∈ s →
    (∀ u ∈ s, ∀ v ∈ domain, r u v → v ∈ s) → b ∈ s

/-- Compute reachability over the finite family of cuts. -/
instance reachesDecidable {α : Type} [DecidableEq α] (domain : Finset α)
    (r : α → α → Prop) [DecidableRel r] (a b : α) :
    Decidable (reaches domain r a b) :=
  inferInstanceAs (Decidable (∀ s ∈ domain.powerset, _ → _ → _))

/-- Finite cuts characterize the reflexive transitive closure exactly. -/
theorem reaches_equiv {α : Type} [DecidableEq α] (domain : Finset α)
    (r : α → α → Prop) [DecidableRel r] (a b : α) (ha : a ∈ domain) :
    reaches domain r a b ↔ Relation.ReflTransGen (restricted domain r) a b := by
  classical
  constructor
  · intro h
    let s := domain.filter (Relation.ReflTransGen (restricted domain r) a)
    have hs : s ∈ domain.powerset := by simp [s, Finset.mem_powerset]
    have has : a ∈ s := by simp [s, ha, Relation.ReflTransGen.refl]
    have closed : ∀ u ∈ s, ∀ v ∈ domain, r u v → v ∈ s := by
      intro u hu v hv huv
      obtain ⟨huu, hur⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hv, hur.tail ⟨huu, hv, huv⟩⟩
    exact (Finset.mem_filter.mp (h s hs has closed)).2
  · intro h s hs has closed
    induction h with
    | refl => exact has
    | @tail v z hv hz ih => exact closed v ih z hz.2.1 hz.2.2

/-- A finite weighted walk carries the original edge relation at each step. -/
inductive Walk (g : WeightedGraph) : Nat → Nat → Int → Prop
  | refl (u : Nat) : Walk g u u 0
  | step {u x v : Nat} {we wr : Int} :
      g.has_edge u x we → Walk g x v wr → Walk g u v (we + wr)

/-- Concatenate two weighted walks, adding their weights. -/
theorem Walk.trans {g : WeightedGraph} {u v z : Nat} {w t : Int}
    (h : Walk g u v w) (k : Walk g v z t) : Walk g u z (w + t) := by
  induction h with
  | refl => simpa using k
  | step he ht ih => simpa [Int.add_assoc] using Walk.step he (ih k)

/-- Nonnegative graph edges give nonnegative walk weights. -/
theorem Walk.nonnegative {g : WeightedGraph} (hn : g.weights_non_negative)
    {u v : Nat} {w : Int} (h : Walk g u v w) : 0 ≤ w := by
  induction h with
  | refl => omega
  | step he ht ih => exact add_nonneg (hn _ _ _ he) ih

/-- Every nonempty relationally weighted list is an original path. -/
theorem weighted_is_path (g : WeightedGraph) (p : List Nat) (w : Int)
    (hne : p ≠ []) (hw : g.path_has_weight p w) : g.is_path p := by
  induction p generalizing w with
  | nil => contradiction
  | cons u tail ih =>
    cases tail with
    | nil => simp [WeightedGraph.is_path]
    | cons v rest =>
      obtain ⟨we, wr, he, ht, _⟩ := hw
      have hp := ih wr (by simp) ht
      refine ⟨by simp, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using (show ∃ we, g.has_edge u v we from ⟨we, he⟩)
      | succ i =>
        simpa using hp.2 i (by simpa using hi)

/-- Original weighted lists induce weighted walks with the same endpoints. -/
theorem walk_of_list (g : WeightedGraph) (p : List Nat) (u v : Nat) (w : Int)
    (hh : p.head? = some u) (hl : p.getLast? = some v)
    (hw : g.path_has_weight p w) : Walk g u v w := by
  induction p generalizing u w with
  | nil => simp at hh
  | cons x tail ih =>
    have hx : x = u := by simpa using hh
    subst x
    cases tail with
    | nil =>
      have huv : u = v := by simpa using hl
      have hw0 : w = 0 := hw
      subst v
      subst w
      exact Walk.refl u
    | cons x rest =>
      obtain ⟨we, wr, he, ht, hsum⟩ := hw
      subst w
      exact Walk.step he (ih x wr rfl (by simpa using hl) ht)

/-- Weighted walks have original list witnesses. -/
theorem Walk.list_witness {g : WeightedGraph} {u v : Nat} {w : Int}
    (h : Walk g u v w) :
    ∃ p, g.is_path p ∧ p.head? = some u ∧ p.getLast? = some v ∧ g.path_has_weight p w := by
  induction h with
  | refl u => exact ⟨[u], by simp [WeightedGraph.is_path], rfl, rfl, rfl⟩
  | @step u x v we wr he ht ih =>
    obtain ⟨p, hp, hh, hl, hw⟩ := ih
    cases p with
    | nil => simp at hh
    | cons y rest =>
      have hy : y = x := by simpa using hh
      subst y
      have hw' : g.path_has_weight (u :: x :: rest) (we + wr) := ⟨we, wr, he, hw, rfl⟩
      exact ⟨u :: x :: rest, weighted_is_path g _ _ (by simp) hw', rfl,
        by simpa using hl, hw'⟩

/-- Every edge in a well-formed graph has an in-range destination. -/
theorem edge_target {g : WeightedGraph} (hf : g.well_formed)
    {u v : Nat} {w : Int} (he : g.has_edge u v w) : v < g.size := by
  obtain ⟨hu, p, hp, hv, hw⟩ := he
  simpa [hv] using (hf u hu).1 p hp

/-- A transition records a nondecreasing cumulative weight. -/
def costEdge (g : WeightedGraph) (a b : Nat × Nat) : Prop :=
  a.2 ≤ b.2 ∧ edge g a.1 b.1 ((b.2 : Int) - a.2)

/-- Compute transitions between cumulative-weight states. -/
instance costEdgeDecidable (g : WeightedGraph) : DecidableRel (costEdge g) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Enumerate vertex and cumulative-weight states up to the candidate weight. -/
def costUniverse (g : WeightedGraph) (d : Nat) : Finset (Nat × Nat) :=
  (Finset.range g.size).product (Finset.range (d + 1))

/-- Decide existence of an exact nonnegative path weight. -/
def exactWeight (g : WeightedGraph) (s v d : Nat) : Prop :=
  reaches (costUniverse g d) (costEdge g) (s, 0) (v, d)

/-- Compute exact weight existence by finite reachability. -/
instance exactWeightDecidable (g : WeightedGraph) (s v d : Nat) :
    Decidable (exactWeight g s v d) := inferInstanceAs (Decidable (reaches _ _ _ _))

/-- Cumulative-state transitions telescope to a weighted walk. -/
theorem cost_walk (g : WeightedGraph) (d : Nat) (a b : Nat × Nat)
    (h : Relation.ReflTransGen (restricted (costUniverse g d) (costEdge g)) a b) :
    Walk g a.1 b.1 ((b.2 : Int) - a.2) := by
  induction h with
  | refl => simpa using Walk.refl a.1
  | @tail v z hv hz ih =>
    have he := (edge_equiv g v.1 z.1 _).mp hz.2.2.2
    have step := Walk.step he (Walk.refl z.1)
    have joined := ih.trans step
    convert joined using 1 <;> omega

/-- Lift a nonnegative weighted walk into a finite cumulative-weight domain. -/
theorem Walk.lift_cost {g : WeightedGraph} (hf : g.well_formed)
    (hn : g.weights_non_negative) {u v : Nat} {w : Int} (h : Walk g u v w)
    (hu : u < g.size) (c d : Nat) (bound : (c : Int) + w ≤ d) :
    Relation.ReflTransGen (restricted (costUniverse g d) (costEdge g))
      (u, c) (v, c + w.toNat) := by
  induction h generalizing c with
  | refl u => simpa using (Relation.ReflTransGen.refl :
      Relation.ReflTransGen (restricted (costUniverse g d) (costEdge g)) (u, c) (u, c))
  | @step u x v we wr he ht ih =>
    have hwe := hn u x we he
    have hwr := ht.nonnegative hn
    have hx := edge_target hf he
    have tail := ih hx (c + we.toNat) (by omega)
    have first : restricted (costUniverse g d) (costEdge g)
        (u, c) (x, c + we.toNat) := by
      refine ⟨?_, ?_, ?_⟩
      · simp [costUniverse, hu]
        omega
      · simp [costUniverse, hx]
        omega
      · refine ⟨by omega, ?_⟩
        apply (edge_equiv g u x _).mpr
        convert he using 1 <;> omega
    have hend : c + (we + wr).toNat = c + we.toNat + wr.toNat := by omega
    simpa only [hend] using tail.head first

/-- Exact finite reachability agrees with original weighted walks. -/
theorem exactWeight_equiv (g : WeightedGraph) (s v d : Nat)
    (hf : g.well_formed) (hn : g.weights_non_negative) (hs : s < g.size) :
    exactWeight g s v d ↔ Walk g s v d := by
  rw [exactWeight, reaches_equiv _ _ _ _ (by simp [costUniverse, hs])]
  constructor
  · intro h
    simpa using cost_walk g d (s, 0) (v, d) h
  · intro h
    simpa using h.lift_cost hf hn hs 0 d (by omega)

/-- Decide adjacency while hiding the stored weight. -/
def connected (g : WeightedGraph) (u v : Nat) : Prop :=
  u < g.size ∧ ∃ p ∈ g.adj.getD u #[], p.1 = v

/-- Compute weight-independent adjacency. -/
instance connectedDecidable (g : WeightedGraph) : DecidableRel (connected g) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ ∃ p ∈ _, _))

/-- Finite adjacency witnesses are exactly the original weighted edges. -/
theorem connected_equiv (g : WeightedGraph) (u v : Nat) :
    connected g u v ↔ ∃ w, g.has_edge u v w := by
  constructor
  · rintro ⟨hu, p, hp, hv⟩
    exact ⟨p.2, hu, p, hp, hv, rfl⟩
  · rintro ⟨w, hu, p, hp, hv, hw⟩
    exact ⟨hu, p, hp, hv⟩

/-- Finite vertex reachability agrees with existence of a weighted walk. -/
theorem vertex_reaches_equiv (g : WeightedGraph) (s v : Nat)
    (hf : g.well_formed) (hs : s < g.size) :
    reaches (Finset.range g.size) (connected g) s v ↔ ∃ w, Walk g s v w := by
  rw [reaches_equiv _ _ _ _ (by simpa)]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, Walk.refl s⟩
    | @tail x y hx hy ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨we, he⟩ := (connected_equiv g x y).mp hy.2.2
      exact ⟨w + (we + 0), hw.trans (Walk.step he (Walk.refl y))⟩
  · rintro ⟨w, h⟩
    induction h with
    | refl => exact .refl
    | @step u x v we wr he ht ih =>
      have hx := edge_target hf he
      exact (ih hx).head ⟨by simpa using hs, by simpa using hx,
        (connected_equiv g u x).mpr ⟨we, he⟩⟩

/-- Decide shortest distance by exact attainment and exclusion of smaller weights. -/
def shortest (g : WeightedGraph) (s v : Nat) (d : Int) : Prop :=
  0 ≤ d ∧ exactWeight g s v d.toNat ∧
    ∀ k : Fin d.toNat, ¬ exactWeight g s v k.val

/-- Compute the finite shortest-distance predicate. -/
instance shortestDecidable (g : WeightedGraph) (s v : Nat) (d : Int) :
    Decidable (shortest g s v d) := inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ k : Fin d.toNat, _))

/-- Finite shortest distances agree with the original universal path specification. -/
theorem shortest_equiv (g : WeightedGraph) (s v : Nat) (d : Int)
    (hf : g.well_formed) (hn : g.weights_non_negative) (hs : s < g.size) :
    shortest g s v d ↔ g.is_shortest_dist s v d := by
  constructor
  · rintro ⟨hd, hw, hmin⟩
    have hw' : Walk g s v d := by
      convert (exactWeight_equiv g s v d.toNat hf hn hs).mp hw using 1 <;> omega
    refine ⟨hw'.list_witness, ?_⟩
    intro p w hp hh hl hweight
    have walk := walk_of_list g p s v w hh hl hweight
    have hwpos := walk.nonnegative hn
    by_contra hlt
    have hk : w.toNat < d.toNat := by omega
    apply hmin ⟨w.toNat, hk⟩
    apply (exactWeight_equiv g s v w.toNat hf hn hs).mpr
    convert walk using 1 <;> omega
  · rintro ⟨⟨p, hp, hh, hl, hw⟩, hmin⟩
    have walk := walk_of_list g p s v d hh hl hw
    have hd := walk.nonnegative hn
    refine ⟨hd, ?_, ?_⟩
    · apply (exactWeight_equiv g s v d.toNat hf hn hs).mpr
      convert walk using 1 <;> omega
    · intro k hk
      obtain ⟨q, hq, hqh, hql, hqw⟩ :=
        ((exactWeight_equiv g s v k.val hf hn hs).mp hk).list_witness
      have := hmin q k.val hq hqh hql hqw
      have := k.isLt
      omega

/-- Shortest distance from a vertex to itself is zero. -/
theorem self_distance (g : WeightedGraph) (s : Nat) (d : Int)
    (hn : g.weights_non_negative) (h : g.is_shortest_dist s s d) : d = 0 := by
  obtain ⟨⟨p, hp, hh, hl, hw⟩, hmin⟩ := h
  have hnonneg := (walk_of_list g p s s d hh hl hw).nonnegative hn
  have hzero := hmin [s] 0 (by simp [WeightedGraph.is_path]) rfl rfl rfl
  omega

/-- Every original path admits a relational weight supplied by its stored edges. -/
theorem path_weight_exists (g : WeightedGraph) (p : List Nat) (hp : g.is_path p) :
    ∃ w, g.path_has_weight p w := by
  induction p with
  | nil => exact ⟨0, rfl⟩
  | cons u tail ih =>
    cases tail with
    | nil => exact ⟨0, rfl⟩
    | cons v rest =>
      obtain ⟨we, he⟩ := hp.2 0 (by simp)
      have tailpath : g.is_path (v :: rest) := by
        refine ⟨by simp, ?_⟩
        intro i hi
        simpa using hp.2 (i + 1) (by simpa using hi)
      obtain ⟨wr, hwr⟩ := ih tailpath
      exact ⟨we + wr, we, wr, he, hwr, rfl⟩

/-- Decide the output length, source distance, and each vertex's shortest-distance option. -/
def post (g : WeightedGraph) (s : Nat) (result : List (Option Int)) : Prop :=
  result.length = g.size ∧ result.getD s none = some 0 ∧
  ∀ v : Fin g.size, match result.getD v.val none with
    | some d => shortest g s v.val d
    | none => ¬ reaches (Finset.range g.size) (connected g) s v.val

/-- Compute the finite output predicate. -/
instance postDecidable (g : WeightedGraph) (s : Nat) (result : List (Option Int)) :
    Decidable (post g s result) := by
  haveI : DecidablePred (fun v : Fin g.size => match result.getD v.val none with
      | some d => shortest g s v.val d
      | none => ¬ reaches (Finset.range g.size) (connected g) s v.val) := fun v => by
    dsimp only
    cases result.getD v.val none <;> infer_instance
  unfold post
  infer_instance

/-- The finite output decision preserves every original path clause. -/
theorem post_equiv (g : WeightedGraph) (s : Nat) (result : List (Option Int))
    (h : dijkstra_shortest_paths_precond g s) :
    post g s result ↔ dijkstra_shortest_paths_postcond g s result h := by
  obtain ⟨hf, hs, hn, hb⟩ := h
  have unreachable (v : Nat) :
      reaches (Finset.range g.size) (connected g) s v ↔
      ∃ p, g.is_path p ∧ p.head? = some s ∧ p.getLast? = some v := by
    rw [vertex_reaches_equiv g s v hf hs]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨p, hp, hh, hl, _⟩ := hw.list_witness
      exact ⟨p, hp, hh, hl⟩
    · rintro ⟨p, hp, hh, hl⟩
      obtain ⟨w, hw⟩ := path_weight_exists g p hp
      exact ⟨w, walk_of_list g p s v w hh hl hw⟩
  constructor
  · rintro ⟨hlen, hsource, hvertices⟩
    refine ⟨hlen, ?_⟩
    intro v hv
    have hv' := hvertices ⟨v, hv⟩
    cases ho : result.getD v none with
    | none => simpa only [Fin.val_mk, ho, unreachable v] using hv'
    | some d => exact (shortest_equiv g s v d hf hn hs).mp (by simpa only [Fin.val_mk, ho] using hv')
  · rintro ⟨hlen, hvertices⟩
    refine ⟨hlen, ?_, ?_⟩
    · have hsource := hvertices s hs
      cases ho : result.getD s none with
      | none =>
        simp only [ho] at hsource
        exact False.elim (hsource ⟨[s], by simp [WeightedGraph.is_path], rfl, rfl⟩)
      | some d =>
        have hd := self_distance g s d hn (by simpa only [ho] using hsource)
        simpa [hd] using ho
    · intro v
      have hv := hvertices v.val v.isLt
      cases ho : result.getD v.val none with
      | none => simpa only [ho, unreachable v.val] using hv
      | some d => exact (shortest_equiv g s v.val d hf hn hs).mpr (by simpa only [ho] using hv)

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
def edgeWeight (g : WeightedGraph) (u v : Nat) : Int := lookup v ((g.adj.getD u #[]).toList)

/-- Every original edge has exactly the finite lookup's weight. -/
theorem edgeWeight_eq (g : WeightedGraph) (wf : g.well_formed)
    (u v : Nat) (w : Int) (he : g.has_edge u v w) : edgeWeight g u v = w := by
  rcases he with ⟨hu, p, hp, hv, hw⟩
  have h := lookup_eq v ((g.adj.getD u #[]).toList) p (by simpa [] using hp) hv ?_
  · exact h.trans hw
  · intro q hq hqv
    exact (wf u hu).2 q p (by simpa [] using hq) hp (hqv.trans hv.symm)

/-- Compute the mathematical weight of a finite vertex list. -/
def cost (g : WeightedGraph) : List Nat → Int
  | [] | [_] => 0
  | u :: v :: rest => edgeWeight g u v + cost g (v :: rest)

/-- Decide the stored edges of a nonempty supplied weighted path. -/
def certificatePath (g : WeightedGraph) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain (connected g)

/-- Supplied paths have a finite consecutive-edge decision. -/
instance certificatePathDecidable (g : WeightedGraph) (p : List Nat) :
    Decidable (certificatePath g p) := by
  unfold certificatePath
  infer_instance

/-- Consecutive stored edges preserve Dijkstra's original indexed path predicate. -/
theorem certificate_path_equiv (g : WeightedGraph) (p : List Nat) :
    certificatePath g p ↔ g.is_path p := by
  rw [certificatePath, WeightedGraph.is_path, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    apply (connected_equiv g _ _).mp
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using hp i hi
  · rintro ⟨hn, hp⟩
    refine ⟨List.ne_nil_of_length_pos hn, ?_⟩
    intro i hi
    have he := (connected_equiv g _ _).mpr (hp i hi)
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he

/-- A valid path's original relational weight is the computed weight. -/
theorem cost_equiv (g : WeightedGraph) (wf : g.well_formed) (p : List Nat)
    (hp : certificatePath g p) (w : Int) : g.path_has_weight p w ↔ w = cost g p := by
  induction p using List.twoStepInduction generalizing w with
  | nil => simp [certificatePath] at hp
  | singleton u => simp [WeightedGraph.path_has_weight, cost]
  | cons_cons u v rest ih ihcons =>
    have hc : connected g u v ∧ (v :: rest).IsChain (connected g) := by
      simpa [List.isChain_cons] using hp.2
    have ep : connected g u v := hc.1
    have tail : certificatePath g (v :: rest) := ⟨by simp, hp.2.tail⟩
    constructor
    · rintro ⟨we, wr, he, hr, hw⟩
      rw [ihcons v tail wr] at hr
      rw [← edgeWeight_eq g wf u v we he, hr] at hw
      exact hw
    · intro hw
      obtain ⟨we, he⟩ := (connected_equiv g u v).mp ep
      refine ⟨we, cost g (v :: rest), he, (ihcons v tail _).mpr rfl, ?_⟩
      simpa [cost, edgeWeight_eq g wf u v we he] using hw

/-- Instantiate the original attaining-path existential body. -/
def supplied (g : WeightedGraph) (s v : Nat) (d : Int) (p : List Nat) : Prop :=
  certificatePath g p ∧ p.head? = some s ∧ p.getLast? = some v ∧ cost g p = d

/-- Decide a supplied attaining path without existential path search. -/
instance suppliedDecidable (g : WeightedGraph) (s v : Nat) (d : Int) (p : List Nat) :
    Decidable (supplied g s v d p) := by
  unfold supplied
  infer_instance

/-- The supplied attaining decision preserves all original witness clauses. -/
theorem supplied_equiv (g : WeightedGraph) (wf : g.well_formed)
    (s v : Nat) (d : Int) (p : List Nat) :
    supplied g s v d p ↔ g.is_path p ∧ p.head? = some s ∧
      p.getLast? = some v ∧ g.path_has_weight p d := by
  constructor
  · rintro ⟨hp, hs, hv, hw⟩
    exact ⟨(certificate_path_equiv g p).mp hp, hs, hv,
      (cost_equiv g wf p hp d).mpr hw.symm⟩
  · rintro ⟨hp, hs, hv, hw⟩
    have hp' := (certificate_path_equiv g p).mpr hp
    exact ⟨hp', hs, hv, ((cost_equiv g wf p hp' d).mp hw).symm⟩

/-- Decide the original distance-presence and competing-weight conclusions. -/
def suppliedLemma (g : WeightedGraph) (p : List Nat) (r : Option Int) : Prop :=
  match r with
  | none => False
  | some d => cost g p ≥ d

/-- Competing-path conclusions have finite optional-distance decisions. -/
instance suppliedLemmaDecidable (g : WeightedGraph) (p : List Nat) (r : Option Int) :
    Decidable (suppliedLemma g p r) := by
  cases r <;> unfold suppliedLemma <;> infer_instance

/-- A valid supplied competitor preserves the original relational-weight lower bound. -/
theorem supplied_lemma_equiv (g : WeightedGraph) (wf : g.well_formed)
    (p : List Nat) (hp : certificatePath g p) (r : Option Int) :
    suppliedLemma g p r ↔ match r with
      | none => False
      | some d => ∀ w, g.path_has_weight p w → w ≥ d := by
  cases r with
  | none => rfl
  | some d =>
    constructor
    · intro hc w hw
      have he := (cost_equiv g wf p hp w).mp hw
      simpa [suppliedLemma, he] using hc
    · intro h
      exact h (cost g p) ((cost_equiv g wf p hp _).mpr rfl)

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an optional signed distance. -/
def distance (j : Lean.Json) : Except String (Option Int) :=
  if j == .null then pure none else some <$> integer j

/-- Decode an adjacency pair without narrowing either integer domain. -/
def adjacencyPair (j : Lean.Json) : Except String (Nat × Int) := do
  let a ← j.getArr?
  if a.size != 2 then throw "expected an edge pair"
  pure (← natural a[0]!, ← integer a[1]!)

/-- Decode a weighted graph and decide the original contracts for a candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let rows ← (← input.getObjVal? "graph").getArr?
  let adj ← rows.mapM fun row => do (← row.getArr?).mapM adjacencyPair
  let s ← natural (← input.getObjVal? "start")
  let result ← (← (← j.getObjVal? "candidate").getArr?).toList.mapM distance
  let g : WeightedGraph := ⟨adj⟩
  let accepted := decide (pre g s)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    let v ← natural (← rawCertificate.getObjVal? "vertex")
    let kind ← (← rawCertificate.getObjVal? "kind").getStr?
    if kind == "lemma" then
      let domain := accepted && decide (certificatePath g p ∧ p.head? = some s)
      return verdict id domain (if domain then
        some (decide (suppliedLemma g p (result.getD (p.getLastD 0) none))) else none)
    let value := result.getD v none
    let domain := accepted && decide (v < g.size) && value.isSome
    return verdict id domain (if domain then
      some (decide (supplied g s v (value.getD 0) p)) else none)
  pure (verdict id accepted (if accepted then some (decide (post g s result)) else none))

end DiffTest

/-- Interpret candidate shortest-path outputs with case-local exception handling. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
