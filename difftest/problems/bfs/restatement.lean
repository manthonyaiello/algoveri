/-! Finite directed walks for the unchanged breadth-first-search contracts. -/

namespace DiffTest

/-- Decide a stored directed edge. -/
instance edgeDecidable (g : BFSGraph) (u v : Nat) : Decidable (g.has_edge u v) :=
  inferInstanceAs (Decidable (u < g.adj.size ∧ v ∈ g.adj.getD u #[]))

/-- Decide well-formedness by enumerating stored rows and destinations. -/
def pre (g : BFSGraph) (s t : Nat) : Prop :=
  (∀ u : Fin g.adj.size, ∀ v ∈ g.adj.getD u #[], v < g.adj.size) ∧
    g.size ≤ 10000 ∧ s < g.size ∧ t < g.size

/-- Finite input decisions use the actual adjacency rows. -/
instance preDecidable (g : BFSGraph) (s t : Nat) : Decidable (pre g s t) := by
  unfold pre
  infer_instance

/-- The finite input predicate agrees with every original conjunct. -/
theorem pre_equiv (g : BFSGraph) (s t : Nat) :
    pre g s t ↔ bfs_shortest_path_precond g s t := by
  simp only [pre, bfs_shortest_path_precond, BFSGraph.well_formed]
  constructor
  · rintro ⟨h, rest⟩
    exact ⟨fun u hu => h ⟨u, hu⟩, rest⟩
  · rintro ⟨h, rest⟩
    exact ⟨fun u => h u u.isLt, rest⟩

/-- A walk records the vertices after its starting vertex, retaining repetitions. -/
def route (g : BFSGraph) : Nat → Nat → List Nat → Prop
  | u, t, [] => u = t
  | u, t, v :: p => g.has_edge u v ∧ route g v t p

/-- Each finite walk is decidable. -/
instance routeDecidable (g : BFSGraph) (u t : Nat) (p : List Nat) :
    Decidable (route g u t p) := by
  induction p generalizing u with
  | nil => exact inferInstanceAs (Decidable (u = t))
  | cons v p ih =>
    letI := ih v
    exact inferInstanceAs (Decidable (g.has_edge u v ∧ route g v t p))

/-- The original indexed edge predicate is the standard list-chain predicate. -/
theorem path_chain (g : BFSGraph) (p : List Nat) :
    g.is_path p ↔ p ≠ [] ∧ p.IsChain g.has_edge := by
  rw [BFSGraph.is_path, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨by intro he; simp [he] at hn, ?_⟩
    intro i hi
    have hi0 : i < p.length := by omega
    simpa [hi0, hi] using hp i hi
  · rintro ⟨hn, hp⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    have hi0 : i < p.length := by omega
    simpa [hi0, hi] using hp i hi

/-- Tail-vertex walks preserve the original path and endpoint definitions. -/
theorem route_path (g : BFSGraph) (u t : Nat) (p : List Nat) :
    route g u t p ↔ g.is_path (u :: p) ∧ (u :: p).getLast? = some t := by
  rw [path_chain]
  induction p generalizing u with
  | nil => simp [route, eq_comm]
  | cons v p ih =>
    simp [route, ih, List.isChain_cons_cons, and_assoc]

/-- Removing an initial segment at a visited vertex preserves the remaining walk. -/
theorem route_suffix (g : BFSGraph) {u t v : Nat} {p a b : List Nat}
    (h : route g u t p) (he : u :: p = a ++ v :: b) : route g v t b := by
  induction a generalizing u p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    exact h
  | cons x a ih =>
    cases p with
    | nil => simp at he
    | cons w p =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact ih h.2 he.2

/-- Erasing loops gives a walk with distinct vertices and no greater length. -/
theorem route_reduce (g : BFSGraph) {u t : Nat} {p : List Nat} (h : route g u t p) :
    ∃ q, route g u t q ∧ (u :: q).Nodup ∧ q.length ≤ p.length := by
  induction p generalizing u with
  | nil => exact ⟨[], h, by simp, by simp⟩
  | cons v p ih =>
    obtain ⟨q, hq, hn, hl⟩ := ih h.2
    by_cases hu : u ∈ v :: q
    · obtain ⟨a, b, he⟩ := List.mem_iff_append.mp hu
      refine ⟨b, route_suffix g hq he, ?_, ?_⟩
      · rw [he] at hn
        exact (List.nodup_append.mp hn).2.1
      · have he_len := congrArg List.length he
        simp only [List.length_cons, List.length_append] at he_len
        simp only [List.length_cons]
        omega
    · refine ⟨v :: q, ⟨h.1, hq⟩, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨hu, hn⟩
      · simp only [List.length_cons]
        omega

/-- Every vertex on a well-formed walk from a graph vertex is a graph vertex. -/
theorem route_vertices (g : BFSGraph) (hw : g.well_formed) {u t : Nat} {p : List Nat}
    (hu : u < g.size) (h : route g u t p) : ∀ x ∈ u :: p, x < g.size := by
  induction p generalizing u with
  | nil => simpa using hu
  | cons v p ih =>
    have hv : v < g.size := hw u hu v h.1.2
    exact List.forall_mem_cons.mpr ⟨hu, ih hv h.2⟩

/-- Finite words enumerate every vertex list of bounded length. -/
def words (n : Nat) : Nat → Finset (List Nat)
  | 0 => {[]}
  | k + 1 => insert [] ((Finset.range n).biUnion fun u => (words n k).image (u :: ·))

/-- Word membership is exactly the length and vertex-range restriction. -/
theorem words_mem (n k : Nat) (p : List Nat) :
    p ∈ words n k ↔ p.length ≤ k ∧ ∀ x ∈ p, x < n := by
  induction k generalizing p with
  | zero => cases p <;> simp [words]
  | succ k ih =>
    cases p with
    | nil => simp [words]
    | cons u p =>
      simp [words, ih, and_assoc, and_left_comm, and_comm]

/-- Enumerate the finite walks whose tails contain at most one graph-size of vertices. -/
def walks (g : BFSGraph) (s t : Nat) : Finset (List Nat) :=
  (words g.size g.size).filter (route g s t)

/-- Every walk reduces to a member of the finite enumeration without increasing length. -/
theorem finite_walk (g : BFSGraph) {s t : Nat} (hpre : bfs_shortest_path_precond g s t)
    {p : List Nat} (hp : route g s t p) :
    ∃ q ∈ walks g s t, q.length ≤ p.length := by
  obtain ⟨q, hq, hn, hl⟩ := route_reduce g hp
  have hv := route_vertices g hpre.1 hpre.2.2.1 hq
  have hs : (s :: q).toFinset ⊆ Finset.range g.size := by
    intro x hx
    exact Finset.mem_range.mpr (hv x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn, Finset.card_range] at hc
  refine ⟨q, Finset.mem_filter.mpr ⟨(words_mem _ _ _).mpr ⟨?_, ?_⟩, hq⟩, hl⟩
  · simp only [List.length_cons] at hc
    omega
  · intro x hx
    exact hv x (List.mem_cons_of_mem s hx)

/-- Reachability in the original is existence of a tail-vertex walk. -/
theorem reachable_routes (g : BFSGraph) (s t : Nat) :
    g.reachable s t ↔ ∃ p, route g s t p := by
  constructor
  · rintro ⟨p, hp, hh, ht⟩
    cases p with
    | nil => simp [BFSGraph.is_path] at hp
    | cons u p =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst u
      exact ⟨p, (route_path g s t p).mpr ⟨hp, ht⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hc, ht⟩ := (route_path g s t p).mp hp
    exact ⟨s :: p, hc, rfl, ht⟩

/-- The original shortest-distance predicate minimizes the lengths of tail-vertex walks. -/
theorem shortest_routes (g : BFSGraph) (s t d : Nat) :
    g.is_shortest_distance s t d ↔
      (∃ p, route g s t p ∧ p.length = d) ∧ ∀ p, route g s t p → d ≤ p.length := by
  constructor
  · rintro ⟨⟨p, hp, hh, ht, hl⟩, hmin⟩
    constructor
    · cases p with
      | nil => simp [BFSGraph.is_path] at hp
      | cons u p =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst u
        refine ⟨p, (route_path g s t p).mpr ⟨hp, ht⟩, ?_⟩
        simpa using hl
    · intro p hp
      obtain ⟨hc, ht⟩ := (route_path g s t p).mp hp
      have hm := hmin (s :: p) hc rfl ht
      simpa using hm
  · rintro ⟨⟨p, hp, hl⟩, hmin⟩
    obtain ⟨hc, ht⟩ := (route_path g s t p).mp hp
    refine ⟨⟨s :: p, hc, rfl, ht, by simpa using hl⟩, ?_⟩
    intro q hq hh hlast
    cases q with
    | nil => simp [BFSGraph.is_path] at hq
    | cons u q =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst u
      have hm := hmin q ((route_path g s t q).mpr ⟨hq, hlast⟩)
      simpa using hm

/-- Decide absence of a walk or its minimum length over the finite enumeration. -/
def post (g : BFSGraph) (s t : Nat) : Option Nat → Prop
  | none => walks g s t = ∅
  | some d => (∃ p ∈ walks g s t, p.length = d) ∧ ∀ p ∈ walks g s t, d ≤ p.length

/-- Candidate distances remain unbounded naturals in the finite decision. -/
instance postDecidable (g : BFSGraph) (s t : Nat) (r : Option Nat) :
    Decidable (post g s t r) := by
  cases r <;> unfold post <;> infer_instance

/-- Loop removal makes the finite output decision equivalent to the unchanged original. -/
theorem scalar_post_equiv (g : BFSGraph) (s t : Nat) (r : Option Nat)
    (h : bfs_shortest_path_precond g s t) :
    post g s t r ↔ bfs_shortest_path_postcond g s t r h := by
  cases r with
  | none =>
    simp only [post, bfs_shortest_path_postcond, reachable_routes]
    constructor
    · intro he ⟨p, hp⟩
      obtain ⟨q, hq, _⟩ := finite_walk g h hp
      simp [he] at hq
    · intro hn
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hn ⟨p, (Finset.mem_filter.mp hp).2⟩
  | some d =>
    rw [bfs_shortest_path_postcond, shortest_routes]
    constructor
    · rintro ⟨⟨p, hp, hl⟩, hmin⟩
      refine ⟨⟨p, (Finset.mem_filter.mp hp).2, hl⟩, ?_⟩
      intro q hq
      obtain ⟨z, hz, hlen⟩ := finite_walk g h hq
      exact le_trans (hmin z hz) hlen
    · rintro ⟨⟨p, hp, hl⟩, hmin⟩
      obtain ⟨q, hq, hlen⟩ := finite_walk g h hp
      have hlow := hmin q (Finset.mem_filter.mp hq).2
      refine ⟨⟨q, hq, by omega⟩, ?_⟩
      intro z hz
      exact hmin z (Finset.mem_filter.mp hz).2

/-- Instantiate the original path existential with a supplied finite list. -/
def supplied (g : BFSGraph) (s t : Nat) (d : Nat) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain g.has_edge ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.length = d + 1

/-- Decide every supplied path clause over its stored vertices. -/
instance suppliedDecidable (g : BFSGraph) (s t : Nat) (d : Nat) (p : List Nat) :
    Decidable (supplied g s t d p) := by
  unfold supplied
  infer_instance

/-- Supplied paths preserve the original witness's path and endpoint clauses. -/
theorem supplied_equiv (g : BFSGraph) (s t : Nat) (d : Nat) (p : List Nat) :
    supplied g s t d p ↔
      g.is_path p ∧ p.head? = some s ∧ p.getLast? = some t ∧ p.length = d + 1 := by
  simp only [supplied, path_chain, and_assoc]

/-- Audit the supplied-certificate bridge alongside the scalar equivalence. -/
theorem post_equiv (g : BFSGraph) (s t : Nat) (r : Option Nat)
    (h : bfs_shortest_path_precond g s t) : post g s t r ↔ bfs_shortest_path_postcond g s t r h := by
  exact And.left ⟨scalar_post_equiv g s t r h, supplied_equiv g s t 0 []⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an optional natural distance. -/
def distance (j : Lean.Json) : Except String (Option Nat) :=
  if j == .null then pure none else some <$> natural j

/-- Decode and decide one graph, endpoints and candidate distance. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let rows ← (← input.getObjVal? "adj").getArr?
  let adj ← rows.mapM fun row => do
    (← row.getArr?).mapM natural
  let g : BFSGraph := ⟨adj⟩
  let s ← natural (← input.getObjVal? "start")
  let t ← natural (← input.getObjVal? "target")
  let r ← distance (← j.getObjVal? "candidate")
  let accepted := decide (pre g s t)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    return verdict id accepted (if accepted then some (decide (supplied g s t (r.getD 0) p)) else none)
  pure (verdict id accepted (if accepted then some (decide (post g s t r)) else none))

end DiffTest

/-- Interpret the graph-distance judge with an exception boundary for every case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
