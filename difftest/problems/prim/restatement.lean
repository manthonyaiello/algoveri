/-! Finite graph and spanning-tree decisions for the original Prim contracts. -/

namespace DiffTest

/-- Compare the stored fields of candidate edges. -/
instance mstEdgeDecidableEq : DecidableEq MSTEdge := fun a b =>
  decidable_of_iff (a.u = b.u ∧ a.v = b.v ∧ a.w = b.w) (by cases a; cases b; simp)

/-- Enumerate an adjacency row as a list. -/
def row (g : WeightedGraph) (u : Nat) := (g.adj.getD u #[]).toList

/-- Decide exact directed-edge membership. -/
def edge (g : WeightedGraph) (u v : Nat) (w : Int) : Prop :=
  u < g.size ∧ (v, w) ∈ row g u

/-- Decide the finite edge predicate. -/
instance edgeDecidable (g : WeightedGraph) (u v : Nat) (w : Int) :
    Decidable (edge g u v w) := inferInstanceAs (Decidable (_ ∧ _))

/-- Stored-edge membership agrees with the original existential. -/
theorem edge_equiv (g : WeightedGraph) (u v : Nat) (w : Int) :
    edge g u v w ↔ g.has_edge u v w := by
  simp only [edge, row, WeightedGraph.has_edge]
  constructor
  · rintro ⟨hu, hp⟩
    exact ⟨hu, (v,w), by simpa using hp, rfl, rfl⟩
  · rintro ⟨hu, p, hp, hv, hw⟩
    have he : p = (v,w) := Prod.ext hv hw
    subst p
    exact ⟨hu, by simpa using hp⟩

/-- Decide the original bounds and equality-based row simplicity. -/
def formed (g : WeightedGraph) : Prop :=
  ∀ u : Fin g.size,
    (∀ p ∈ row g u, p.1 < g.size) ∧
    (∀ p ∈ row g u, ∀ q ∈ row g u, p.1 = q.1 → p = q)

/-- Decide finite graph well-formedness. -/
instance formedDecidable (g : WeightedGraph) : Decidable (formed g) :=
  inferInstanceAs (Decidable (∀ u : Fin g.size, _))

/-- Finite row checks preserve the original treatment of repeated entries. -/
theorem formed_equiv (g : WeightedGraph) : formed g ↔ g.well_formed := by
  simp only [formed, WeightedGraph.well_formed, row]
  constructor
  · intro h u hu
    exact ⟨by simpa using (h ⟨u,hu⟩).1,
      fun p q hp hq => (h ⟨u,hu⟩).2 p (by simpa using hp) q (by simpa using hq)⟩
  · intro h u
    exact ⟨by simpa using (h u u.isLt).1,
      fun p hp q hq => (h u u.isLt).2 p q (by simpa using hp) (by simpa using hq)⟩

/-- Decide size and weight limits on the stored adjacency entries. -/
def bounded (g : WeightedGraph) : Prop :=
  g.size ≤ 100000 ∧ ∀ u : Fin g.size, ∀ p ∈ row g u,
    -100000 ≤ p.2 ∧ p.2 ≤ 100000

/-- Decide finite weight bounds. -/
instance boundedDecidable (g : WeightedGraph) : Decidable (bounded g) :=
  inferInstanceAs (Decidable (_ ∧ ∀ u : Fin g.size, _))

/-- Stored weight checks cover exactly the original edge quantifiers. -/
theorem bounded_equiv (g : WeightedGraph) : bounded g ↔ g.weights_bounded := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro u v w he
    rcases (edge_equiv g u v w).mpr he with ⟨hu, hp⟩
    exact h ⟨u,hu⟩ (v,w) hp
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro u p hp
    exact h u p.1 p.2 ((edge_equiv g u p.1 p.2).mp ⟨u.isLt, hp⟩)

/-- Decide reverse-edge existence for every stored entry. -/
def symmetric (g : WeightedGraph) : Prop :=
  ∀ u : Fin g.size, ∀ p ∈ row g u, edge g p.1 u p.2

/-- Decide finite adjacency symmetry. -/
instance symmetricDecidable (g : WeightedGraph) : Decidable (symmetric g) :=
  inferInstanceAs (Decidable (∀ u : Fin g.size, _))

/-- Stored reverse-edge checks agree with the original universal condition. -/
theorem symmetric_equiv (g : WeightedGraph) : symmetric g ↔
    ∀ u v w, g.has_edge u v w → g.has_edge v u w := by
  constructor
  · intro h u v w he
    rcases (edge_equiv g u v w).mpr he with ⟨hu, hp⟩
    exact (edge_equiv g v u w).mp (h ⟨u,hu⟩ (v,w) hp)
  · intro h u p hp
    exact (edge_equiv g p.1 u p.2).mpr
      (h u p.1 p.2 ((edge_equiv g u p.1 p.2).mp ⟨u.isLt,hp⟩))

/-- Express a nonempty path using the original index convention. -/
def follows (r : Nat → Nat → Prop) (p : List Nat) : Prop :=
  p.length > 0 ∧ ∀ i, i + 1 < p.length → r (p.getD i 0) (p.getD (i+1) 0)

/-- Consecutive-index edges agree with a list chain. -/
theorem follows_equiv (r : Nat → Nat → Prop) (p : List Nat) :
    follows r p ↔ p ≠ [] ∧ p.IsChain r := by
  simp only [follows, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨List.ne_nil_of_length_pos hn, ?_⟩
    intro i hi
    simpa only [List.getD_eq_getElem _ _ (by omega : i < p.length),
      List.getD_eq_getElem _ _ hi] using h i hi
  · rintro ⟨hn, h⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    simpa only [List.getD_eq_getElem _ _ (by omega : i < p.length),
      List.getD_eq_getElem _ _ hi] using h i hi

/-- Path witnesses are exactly reflexive transitive reachability. -/
theorem path_equiv (r : Nat → Nat → Prop) (u v : Nat) :
    (∃ p, p.head? = some u ∧ p.getLast? = some v ∧ follows r p) ↔
      Relation.ReflTransGen r u v := by
  constructor
  · rintro ⟨p, hu, hv, hp⟩
    rcases (follows_equiv r p).mp hp with ⟨hn, hc⟩
    have hh : p.head hn = u := by simpa [List.head?_eq_some_head hn] using hu
    have hl : p.getLast hn = v := by simpa [List.getLast?_eq_some_getLast hn] using hv
    simpa [hh, hl] using List.relationReflTransGen_of_exists_isChain p hc hn
  · intro h
    obtain ⟨p, hn, hc, hh, hl⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
    exact ⟨p, by simpa [List.head?_eq_some_head hn] using congrArg some hh,
      by simpa [List.getLast?_eq_some_getLast hn] using congrArg some hl,
      (follows_equiv r p).mpr ⟨hn,hc⟩⟩

/-- Restrict an undirected relation to the finite vertex type. -/
def finiteGraph (n : Nat) (r : Nat → Nat → Prop) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => r u.val v.val)

/-- Finite graph adjacency is decidable whenever its relation is. -/
instance finiteAdj (n : Nat) (r : Nat → Nat → Prop) [DecidableRel r] :
    DecidableRel (finiteGraph n r).Adj := inferInstanceAs
      (DecidableRel (SimpleGraph.fromRel (fun u v : Fin n => r u.val v.val)).Adj)

/-- Finite connectivity decides all paths using Mathlib's bounded walk enumeration. -/
def connected (n : Nat) (r : Nat → Nat → Prop) : Prop := (finiteGraph n r).Preconnected

/-- Enumerate finite simple-graph reachability. -/
instance connectedDecidable (n : Nat) (r : Nat → Nat → Prop) [DecidableRel r] :
    Decidable (connected n r) := inferInstanceAs (Decidable (finiteGraph n r).Preconnected)

/-- Symmetric bounded relations retain exactly their original path witnesses. -/
theorem connected_equiv (n : Nat) (r : Nat → Nat → Prop)
    (hs : ∀ u v, r u v → r v u) (hb : ∀ u v, r u v → u < n ∧ v < n) :
    connected n r ↔ ∀ u v, u < n → v < n →
      ∃ p, p.head? = some u ∧ p.getLast? = some v ∧ follows r p := by
  have forward : ∀ {u v}, Relation.ReflTransGen r u v →
      ∀ hu hv, (finiteGraph n r).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
    intro u v h
    induction h with
    | refl => intro hu hv; exact SimpleGraph.Reachable.refl _
    | @tail v w huv hvw ih =>
      intro hu hw
      have hv := (hb v w hvw).1
      apply (ih hu hv).trans
      by_cases he : v = w
      · subst w
        exact SimpleGraph.Reachable.refl _
      · exact ⟨SimpleGraph.Walk.cons ⟨by simpa using he, Or.inl hvw⟩ .nil⟩
  have backward : ∀ u v : Fin n, (finiteGraph n r).Reachable u v →
      Relation.ReflTransGen r u.val v.val := by
    intro u v h
    have h' := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    clear h
    induction h' with
    | refl => exact .refl
    | @tail v w huv hvw ih =>
      rcases hvw with ⟨_, hvw | hwv⟩
      · exact ih.tail hvw
      · exact ih.tail (hs _ _ hwv)
  constructor
  · intro h u v hu hv
    exact (path_equiv r u v).mpr (backward ⟨u,hu⟩ ⟨v,hv⟩ (h _ _))
  · intro h u v
    exact forward ((path_equiv r u v).mp (h u v u.isLt v.isLt)) u.isLt v.isLt

/-- Decide whether any weight connects the given directed endpoints. -/
def anyEdge (g : WeightedGraph) (u v : Nat) : Prop :=
  u < g.size ∧ ∃ p ∈ row g u, p.1 = v

/-- Decide directed adjacency through stored entries. -/
instance anyEdgeDecidable (g : WeightedGraph) : DecidableRel (anyEdge g) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ ∃ p ∈ row g _, _))

/-- Finite adjacency agrees with existential weighted adjacency. -/
theorem anyEdge_equiv (g : WeightedGraph) (u v : Nat) :
    anyEdge g u v ↔ ∃ w, g.has_edge u v w := by
  constructor
  · rintro ⟨hu,p,hp,rfl⟩
    exact ⟨p.2, (edge_equiv g u p.1 p.2).mp ⟨hu,hp⟩⟩
  · rintro ⟨w, he⟩
    rcases (edge_equiv g u v w).mpr he with ⟨hu,hp⟩
    exact ⟨hu,(v,w),hp,rfl⟩

/-- Decide all conjuncts in an order that rejects oversized graphs before paths. -/
def pre (g : WeightedGraph) : Prop :=
  formed g ∧ g.size > 0 ∧ bounded g ∧ symmetric g ∧ connected g.size (anyEdge g)

/-- Decide the finite input contract. -/
instance preDecidable (g : WeightedGraph) : Decidable (pre g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The finite precondition preserves every original conjunct. -/
theorem pre_equiv (g : WeightedGraph) : pre g ↔ prim_mst_precond g := by
  have conn (hf : formed g) (hs : symmetric g) :
      connected g.size (anyEdge g) ↔ g.is_connected := by
    have symm u v (he : anyEdge g u v) : anyEdge g v u := by
      obtain ⟨w,hw⟩ := (anyEdge_equiv g u v).mp he
      exact (anyEdge_equiv g v u).mpr ⟨w, (symmetric_equiv g).mp hs u v w hw⟩
    have bounds u v (he : anyEdge g u v) : u < g.size ∧ v < g.size := by
      rcases he with ⟨hu,p,hp,rfl⟩
      exact ⟨hu,(hf ⟨u,hu⟩).1 p hp⟩
    simpa only [WeightedGraph.is_connected, path_follows_graph, follows,
      anyEdge_equiv] using connected_equiv g.size (anyEdge g) symm bounds
  constructor
  · rintro ⟨hf, hn, hw, hs, hc⟩
    exact ⟨(formed_equiv g).mp hf, hn, (conn hf hs).mp hc,
      (bounded_equiv g).mp hw, (symmetric_equiv g).mp hs⟩
  · rintro ⟨hf,hn,hc,hw,hs⟩
    have hf' := (formed_equiv g).mpr hf
    have hs' := (symmetric_equiv g).mpr hs
    exact ⟨hf',hn,(bounded_equiv g).mpr hw,hs',(conn hf' hs').mpr hc⟩

/-- Decide undirected candidate-edge membership. -/
def contains (es : List MSTEdge) (u v : Nat) : Prop :=
  ∃ e ∈ es, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)

/-- Decide adjacency in the finite candidate list. -/
instance containsDecidable (es : List MSTEdge) : DecidableRel (contains es) :=
  fun _ _ => inferInstanceAs (Decidable (∃ e ∈ es, _))

/-- Decide the finite spanning-tree contract. -/
def spanning (g : WeightedGraph) (es : List MSTEdge) : Prop :=
  es.length = g.size - 1 ∧ (∀ e ∈ es, edge g e.u e.v e.w) ∧
    connected g.size (contains es)

/-- Decide spanning-tree candidates. -/
instance spanningDecidable (g : WeightedGraph) (es : List MSTEdge) :
    Decidable (spanning g es) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Finite candidate connectivity agrees with the original undirected path condition. -/
theorem spanning_equiv (g : WeightedGraph) (es : List MSTEdge) (hf : formed g) :
    spanning g es ↔ is_spanning_tree g es := by
  have conn (he : ∀ e ∈ es, edge g e.u e.v e.w) :
      connected g.size (contains es) ↔ is_connected_with_edges g es := by
    have hs u v (h : contains es u v) : contains es v u := by
      rcases h with ⟨e,he,h|h⟩
      · exact ⟨e,he,Or.inr h⟩
      · exact ⟨e,he,Or.inl h⟩
    have hb u v (h : contains es u v) : u < g.size ∧ v < g.size := by
      rcases h with ⟨e,hm,h|h⟩ <;>
        have hh := he e hm <;>
        have hv := (hf ⟨e.u,hh.1⟩).1 (e.v,e.w) hh.2
      · rcases h with ⟨rfl,rfl⟩; exact ⟨hh.1,hv⟩
      · rcases h with ⟨rfl,rfl⟩; exact ⟨hv,hh.1⟩
    simpa only [is_connected_with_edges, path_follows_edges, follows,
      contains, edges_contain] using connected_equiv g.size (contains es) hs hb
  constructor
  · rintro ⟨hn,he,hc⟩
    exact ⟨hn,fun e hm => (edge_equiv g e.u e.v e.w).mp (he e hm),(conn he).mp hc⟩
  · rintro ⟨hn,he,hc⟩
    have he' : ∀ e ∈ es, edge g e.u e.v e.w :=
      fun e hm => (edge_equiv g e.u e.v e.w).mpr (he e hm)
    exact ⟨hn,he',(conn he').mpr hc⟩

/-- Enumerate every stored oriented edge, retaining repetitions. -/
def entries (g : WeightedGraph) : List MSTEdge :=
  (List.range g.size).flatMap fun u => (row g u).map fun p => ⟨u,p.1,p.2⟩

/-- Enumeration covers exactly the original valid edge records. -/
theorem entries_equiv (g : WeightedGraph) (e : MSTEdge) :
    e ∈ entries g ↔ edge g e.u e.v e.w := by
  simp only [entries, List.mem_flatMap, List.mem_range, List.mem_map, edge]
  constructor
  · rintro ⟨u,hu,p,hp,he⟩
    cases he
    exact ⟨hu,hp⟩
  · rintro ⟨hu,hp⟩
    exact ⟨e.u,hu,(e.v,e.w),hp,by cases e; rfl⟩

/-- Enumerate fixed-length lists over an explicit finite alphabet with repetitions. -/
def words (alphabet : List MSTEdge) : Nat → List (List MSTEdge)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun e => (words alphabet n).map (e :: ·)

/-- Word enumeration preserves both length and every stored choice. -/
theorem words_equiv (a : List MSTEdge) (n : Nat) (es : List MSTEdge) :
    es ∈ words a n ↔ es.length = n ∧ ∀ e ∈ es, e ∈ a := by
  induction n generalizing es with
  | zero => cases es <;> simp [words]
  | succ n ih =>
    cases es with
    | nil => simp [words]
    | cons e es => simp [words, ih, and_assoc, and_left_comm, and_comm]

/-- Decide spanning and minimal weight over all finitely many fixed-length edge lists. -/
def post (g : WeightedGraph) (es : List MSTEdge) : Prop :=
  spanning g es ∧ ∀ other ∈ words (entries g) (g.size-1),
    spanning g other → total_weight es ≤ total_weight other

/-- Decide the finite output contract. -/
instance postDecidable (g : WeightedGraph) (es : List MSTEdge) : Decidable (post g es) :=
  inferInstanceAs (Decidable (_ ∧ ∀ other ∈ words (entries g) (g.size-1), _))

/-- The finite minimum preserves all original candidate lists, including repetitions. -/
theorem post_equiv (g : WeightedGraph) (es : List MSTEdge) (h : prim_mst_precond g) :
    post g es ↔ prim_mst_postcond g es h := by
  have hf := (formed_equiv g).mpr h.1
  constructor
  · rintro ⟨ht, hm⟩
    refine ⟨(spanning_equiv g es hf).mp ht, ?_⟩
    intro other ho
    have ho' := (spanning_equiv g other hf).mpr ho
    apply hm other ((words_equiv _ _ _).mpr ⟨ho'.1, ?_⟩) ho'
    intro e he
    exact (entries_equiv g e).mpr (ho'.2.1 e he)
  · rintro ⟨ht,hm⟩
    exact ⟨(spanning_equiv g es hf).mpr ht,
      fun other _ ho => hm other ((spanning_equiv g other hf).mp ho)⟩

/-- Instantiate the endpoint and path clauses of a supplied witness. -/
def supplied (r : Nat → Nat → Prop) (s t : Nat) (p : List Nat) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ p ≠ [] ∧ p.IsChain r

/-- Decide all stored endpoint and edge-step clauses. -/
instance suppliedDecidable (r : Nat → Nat → Prop) [DecidableRel r]
    (s t : Nat) (p : List Nat) : Decidable (supplied r s t p) := by
  unfold supplied
  infer_instance

/-- Supplied graph paths preserve each original existential path clause. -/
theorem graph_supplied_equiv (g : WeightedGraph) (s t : Nat) (p : List Nat) :
    supplied (anyEdge g) s t p ↔
      p.head? = some s ∧ p.getLast? = some t ∧ path_follows_graph g p := by
  simpa only [supplied, follows, path_follows_graph, ← anyEdge_equiv] using
    (and_congr Iff.rfl (and_congr Iff.rfl (follows_equiv (anyEdge g) p).symm))

/-- Supplied tree paths preserve the original undirected selected-edge predicate. -/
theorem tree_supplied_equiv (es : List MSTEdge) (s t : Nat) (p : List Nat) :
    supplied (contains es) s t p ↔
      p.head? = some s ∧ p.getLast? = some t ∧ path_follows_edges es p := by
  change (p.head? = some s ∧ p.getLast? = some t ∧ p ≠ [] ∧ p.IsChain (contains es)) ↔
    (p.head? = some s ∧ p.getLast? = some t ∧ follows (contains es) p)
  rw [follows_equiv]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an oriented weighted edge record. -/
def decodeEdge (j : Lean.Json) : Except String MSTEdge := do
  let xs ← j.getArr?
  if xs.size != 3 then throw "expected three edge fields"
  pure ⟨← natural xs[0]!, ← natural xs[1]!, ← integer xs[2]!⟩

/-- Decode one adjacency graph and its candidate spanning-tree list. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let rows ← match input.getObjVal? "empty_rows" with
    | .ok count => pure (Array.replicate (← natural count) (Lean.Json.arr #[]))
    | .error _ => (← input.getObjVal? "adj").getArr?
  let adj ← rows.mapM fun r => do
    let ps ← r.getArr?
    ps.mapM fun p => do
      let xs ← p.getArr?
      if xs.size != 2 then throw "expected two neighbor fields"
      pure (← natural xs[0]!, ← integer xs[1]!)
  let g : WeightedGraph := ⟨adj⟩
  let es ← (← (← j.getObjVal? "candidate").getArr?).toList.mapM decodeEdge
  let accepted := decide (pre g)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    let s ← natural (← rawCertificate.getObjVal? "start")
    let t ← natural (← rawCertificate.getObjVal? "end")
    let kind ← (← rawCertificate.getObjVal? "kind").getStr?
    let domain := accepted && decide (s < g.size ∧ t < g.size) &&
      (kind == "graph" || decide (spanning g es))
    let checked := if kind == "graph" then decide (supplied (anyEdge g) s t p)
                   else decide (supplied (contains es) s t p)
    return verdict id domain (if domain then some checked else none)
  pure (verdict id accepted (if accepted then some (decide (post g es)) else none))

end DiffTest

/-- Interpret each candidate through the shared case-local exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
