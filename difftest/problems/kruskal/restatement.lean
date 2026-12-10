/-! Finite closed-set reachability and exhaustive spanning-tree comparison. -/

deriving instance DecidableEq for MSTEdge

namespace DiffTest

/-- Decide membership of a directed weighted input edge. -/
instance edgeDecidable (g : WeightedGraph) (u v : Nat) (w : Int) :
    Decidable (g.has_edge u v w) := by
  unfold WeightedGraph.has_edge
  infer_instance

/-- A nonempty list is a path of the given binary relation. -/
def path (r : Nat → Nat → Prop) (p : List Nat) : Prop :=
  p ≠ [] ∧ p.IsChain r

/-- The original indexed path clauses agree with list chains. -/
theorem indexed_chain (r : Nat → Nat → Prop) (p : List Nat) :
    (p.length > 0 ∧ ∀ i, i + 1 < p.length → r (p.getD i 0) (p.getD (i+1) 0)) ↔
      path r p := by
  rw [path, List.isChain_iff_getElem]
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨List.ne_nil_of_length_pos hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi
  · rintro ⟨hn, he⟩
    refine ⟨List.length_pos_iff.mpr hn, ?_⟩
    intro i hi
    simpa [List.getD_eq_getElem, Nat.lt_of_succ_lt hi, hi] using he i hi

/-- A path joins its first and last vertices. -/
def reachable (r : Nat → Nat → Prop) (s t : Nat) : Prop :=
  ∃ p, path r p ∧ p.head? = some s ∧ p.getLast? = some t

/-- A singleton is a reflexive path. -/
theorem reachable_self (r : Nat → Nat → Prop) (s : Nat) : reachable r s s :=
  ⟨[s], ⟨by simp, by simp⟩, by simp, by simp⟩

/-- Appending one edge preserves path reachability. -/
theorem reachable_step (r : Nat → Nat → Prop) (s u v : Nat)
    (hr : reachable r s u) (he : r u v) : reachable r s v := by
  obtain ⟨p, ⟨hn, hc⟩, hs, hu⟩ := hr
  refine ⟨p ++ [v], ⟨by simp, ?_⟩, ?_, by simp⟩
  · apply hc.append (by simp)
    intro x hx y hy
    have hx' : u = x := by simpa [hu] using hx
    have hy' : v = y := by simpa using hy
    simpa [hx', hy'] using he
  · simpa [List.head?_append_of_ne_nil _ hn] using hs

/-- A finite vertex set contains every successor of its members. -/
def closed (r : Nat → Nat → Prop) (n : Nat) (a : Finset Nat) : Prop :=
  ∀ u ∈ a, ∀ v : Fin n, r u v → v.val ∈ a

/-- Decide closure using only the finite vertex domain. -/
instance closedDecidable (r : Nat → Nat → Prop) [DecidableRel r]
    (n : Nat) (a : Finset Nat) : Decidable (closed r n a) := by
  unfold closed
  infer_instance

/-- Reachability is membership in every closed subset containing the source. -/
def reach (r : Nat → Nat → Prop) [DecidableRel r] (n s t : Nat) : Prop :=
  ∀ a ∈ (Finset.range n).powerset, s ∈ a → closed r n a → t ∈ a

/-- Enumerate finite vertex subsets to decide reachability. -/
instance reachDecidable (r : Nat → Nat → Prop) [DecidableRel r] (n s t : Nat) :
    Decidable (reach r n s t) := by
  unfold reach
  infer_instance

/-- Closed vertex sets preserve membership along arbitrary original paths. -/
theorem reach_closed (r : Nat → Nat → Prop) (n s t : Nat)
    (hb : ∀ u v, u < n → r u v → v < n)
    (hr : reachable r s t) (a : Finset Nat) (ha : a ⊆ Finset.range n)
    (hs : s ∈ a) (hc : closed r n a) : t ∈ a := by
  obtain ⟨p, ⟨hn, chain⟩, hfirst, hlast⟩ := hr
  have first : p.head hn = s := by simpa [List.head?_eq_some_head hn] using hfirst
  have last : p.getLast hn = t := by simpa [List.getLast?_eq_some_getLast hn] using hlast
  have allmem := List.IsChain.induction (fun x => x ∈ a) p chain
    (fun {u v} he hm => hc u hm ⟨v, hb u v (Finset.mem_range.mp (ha hm)) he⟩ he)
    (fun _ => first ▸ hs)
  exact last ▸ allmem _ (List.getLast_mem hn)

/-- Closed-set enumeration is equivalent to existence of an unbounded path. -/
theorem reach_equiv (r : Nat → Nat → Prop) [DecidableRel r] (n s t : Nat)
    (hb : ∀ u v, u < n → r u v → v < n) (hs : s < n) :
    reach r n s t ↔ reachable r s t := by
  constructor
  · intro hf
    classical
    let a := (Finset.range n).filter (reachable r s)
    have ha : a ∈ (Finset.range n).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hsa : s ∈ a := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, reachable_self r s⟩
    have hc : closed r n a := by
      intro u hu v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt,
        reachable_step r s u v (Finset.mem_filter.mp hu).2 hv⟩
    exact (Finset.mem_filter.mp (hf a ha hsa hc)).2
  · intro hr a ha hsa hc
    exact reach_closed r n s t hb hr a (Finset.mem_powerset.mp ha) hsa hc

/-- Ignore weights when deciding a directed adjacency step. -/
def graphEdge (g : WeightedGraph) (u v : Nat) : Prop :=
  u < g.size ∧ ∃ p ∈ g.adj.getD u #[], p.1 = v

/-- Stored adjacency entries decide a directed step. -/
instance graphEdgeDecidable (g : WeightedGraph) : DecidableRel (graphEdge g) := by
  intro u v
  unfold graphEdge
  infer_instance

/-- The finite adjacency step is exactly the original weight existential. -/
theorem graphEdge_equiv (g : WeightedGraph) (u v : Nat) :
    graphEdge g u v ↔ ∃ w, g.has_edge u v w := by
  simp only [graphEdge, WeightedGraph.has_edge]
  constructor
  · rintro ⟨hu, p, hp, hv⟩
    exact ⟨p.2, hu, p, hp, hv, rfl⟩
  · rintro ⟨w, hu, p, hp, hv, _⟩
    exact ⟨hu, p, hp, hv⟩

/-- Check bounds and the original pair-based simplicity condition finitely. -/
def wellFormed (g : WeightedGraph) : Prop :=
  ∀ u : Fin g.size,
    (∀ p ∈ g.adj.getD u.val #[], p.1 < g.size) ∧
    (∀ p ∈ g.adj.getD u.val #[], ∀ q ∈ g.adj.getD u.val #[], p.1 = q.1 → p = q)

/-- Decide finite well-formedness. -/
instance wellFormedDecidable (g : WeightedGraph) : Decidable (wellFormed g) := by
  unfold wellFormed
  infer_instance

/-- Finite source enumeration preserves well-formedness exactly. -/
theorem wellFormed_equiv (g : WeightedGraph) : wellFormed g ↔ g.well_formed := by
  constructor
  · intro h u hu
    exact ⟨(h ⟨u, hu⟩).1, fun p q hp hq => (h ⟨u, hu⟩).2 p hp q hq⟩
  · intro h u
    exact ⟨(h u u.isLt).1, fun p hp q hq => (h u u.isLt).2 p q hp hq⟩

/-- Check the size and weights at the stored adjacency entries. -/
def weightsBounded (g : WeightedGraph) : Prop :=
  g.size ≤ 100000 ∧ ∀ u : Fin g.size, ∀ p ∈ g.adj.getD u.val #[],
    p.2 ≥ -100000 ∧ p.2 ≤ 100000

/-- Decide stored size and weight bounds. -/
instance weightsDecidable (g : WeightedGraph) : Decidable (weightsBounded g) := by
  unfold weightsBounded
  infer_instance

/-- Stored weight checks preserve the original universally quantified bounds. -/
theorem weights_equiv (g : WeightedGraph) : weightsBounded g ↔ g.weights_bounded := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    rintro u v w ⟨hu, p, hp, hv, hw⟩
    simpa [hw] using h ⟨u, hu⟩ p hp
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun u p hp => h u p.1 p.2 ⟨u.isLt, p, hp, rfl, rfl⟩⟩

/-- Directed steps remain inside a well-formed input graph. -/
theorem graph_bounds (g : WeightedGraph) (hw : g.well_formed) :
    ∀ u v, u < g.size → graphEdge g u v → v < g.size := by
  rintro u v hu ⟨_, p, hp, hv⟩
  exact hv ▸ (hw u hu).1 p hp

/-- Finite ordered vertex pairs decide graph connectivity. -/
def connected (r : Nat → Nat → Prop) [DecidableRel r] (n : Nat) : Prop :=
  ∀ u v : Fin n, reach r n u.val v.val

/-- Decide connectivity by finite vertex and subset enumeration. -/
instance connectedDecidable (r : Nat → Nat → Prop) [DecidableRel r] (n : Nat) :
    Decidable (connected r n) := by
  unfold connected
  infer_instance

/-- Closed-set graph connectivity agrees with the original directed paths. -/
theorem graph_connected_equiv (g : WeightedGraph) (hw : g.well_formed) :
    connected (graphEdge g) g.size ↔ g.is_connected := by
  have hp : ∀ p, path_follows_graph g p ↔ path (graphEdge g) p := by
    intro p
    simp only [path_follows_graph, ← graphEdge_equiv, indexed_chain]
  simp only [connected, WeightedGraph.is_connected]
  constructor
  · intro h u v hu hv
    obtain ⟨p, hc, hs, ht⟩ := (reach_equiv _ _ _ _ (graph_bounds g hw) hu).mp (h ⟨u,hu⟩ ⟨v,hv⟩)
    exact ⟨p, hs, ht, (hp p).mpr hc⟩
  · intro h u v
    apply (reach_equiv _ _ _ _ (graph_bounds g hw) u.isLt).mpr
    obtain ⟨p, hs, ht, hc⟩ := h u v u.isLt v.isLt
    exact ⟨p, (hp p).mp hc, hs, ht⟩

/-- Decide all original input clauses, checking scalar bounds before connectivity. -/
def pre (g : WeightedGraph) : Prop :=
  weightsBounded g ∧ wellFormed g ∧ g.size > 0 ∧ connected (graphEdge g) g.size

/-- Finite preconditions remain decidable on invalid inputs. -/
instance preDecidable (g : WeightedGraph) : Decidable (pre g) := by
  unfold pre
  infer_instance

/-- The executable input predicate is equivalent to the unchanged original. -/
theorem pre_equiv (g : WeightedGraph) : pre g ↔ kruskal_mst_precond g := by
  constructor
  · rintro ⟨hb, hw, hn, hc⟩
    have hw' := (wellFormed_equiv g).mp hw
    exact ⟨hw', hn, (graph_connected_equiv g hw').mp hc, (weights_equiv g).mp hb⟩
  · rintro ⟨hw, hn, hc, hb⟩
    exact ⟨(weights_equiv g).mpr hb, (wellFormed_equiv g).mpr hw, hn,
      (graph_connected_equiv g hw).mpr hc⟩

/-- Decide undirected selected-edge membership without collapsing triples. -/
instance selectedDecidable (es : List MSTEdge) : DecidableRel (edges_contain es) := by
  intro u v
  unfold edges_contain
  infer_instance

/-- Every selected triple is an input edge. -/
def valid (g : WeightedGraph) (es : List MSTEdge) : Prop :=
  ∀ e ∈ es, g.has_edge e.u e.v e.w

/-- Decide validity by inspecting the candidate and stored rows. -/
instance validDecidable (g : WeightedGraph) (es : List MSTEdge) : Decidable (valid g es) := by
  unfold valid
  infer_instance

/-- Valid selected edges stay within the graph vertex domain in either orientation. -/
theorem selected_bounds (g : WeightedGraph) (hw : g.well_formed) (es : List MSTEdge)
    (he : valid g es) : ∀ u v, u < g.size → edges_contain es u v → v < g.size := by
  rintro u v _ ⟨e, hm, hor⟩
  obtain ⟨hu, p, hp, hv, _⟩ := he e hm
  have hv' : e.v < g.size := hv ▸ (hw e.u hu).1 p hp
  rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hv'
  · exact hu

/-- Decide spanning-tree cardinality, validity and undirected connectivity. -/
def tree (g : WeightedGraph) (es : List MSTEdge) : Prop :=
  es.length = g.size - 1 ∧ valid g es ∧ connected (edges_contain es) g.size

/-- Decide the finite spanning-tree predicate. -/
instance treeDecidable (g : WeightedGraph) (es : List MSTEdge) : Decidable (tree g es) := by
  unfold tree
  infer_instance

/-- Finite connectivity preserves the original spanning-tree definition. -/
theorem tree_equiv (g : WeightedGraph) (hw : g.well_formed) (es : List MSTEdge) :
    tree g es ↔ is_spanning_tree g es := by
  have hp : ∀ p, path_follows_edges es p ↔ path (edges_contain es) p := indexed_chain _
  constructor
  · rintro ⟨hn, hv, hc⟩
    refine ⟨hn, hv, ?_⟩
    intro u v hu hv'
    obtain ⟨p, hc', hs, ht⟩ := (reach_equiv _ _ _ _ (selected_bounds g hw es hv) hu).mp
      (hc ⟨u,hu⟩ ⟨v,hv'⟩)
    exact ⟨p, hs, ht, (hp p).mpr hc'⟩
  · rintro ⟨hn, hv, hc⟩
    refine ⟨hn, hv, ?_⟩
    intro u v
    apply (reach_equiv _ _ _ _ (selected_bounds g hw es hv) u.isLt).mpr
    obtain ⟨p, hs, ht, hc'⟩ := hc u v u.isLt v.isLt
    exact ⟨p, (hp p).mp hc', hs, ht⟩

/-- Enumerate all stored triples, retaining their original orientation and weight. -/
def choices (g : WeightedGraph) : Finset MSTEdge :=
  (Finset.range g.size).biUnion fun u =>
    (g.adj.getD u #[]).toList.toFinset.image fun p => ⟨u, p.1, p.2⟩

/-- Enumeration membership is exactly original edge validity. -/
theorem choices_mem (g : WeightedGraph) (e : MSTEdge) :
    e ∈ choices g ↔ e.is_valid g := by
  simp only [choices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    List.mem_toFinset, MSTEdge.is_valid, WeightedGraph.has_edge]
  constructor
  · rintro ⟨u, hu, p, hp, he⟩
    cases he
    exact ⟨hu, p, by simpa using hp, rfl, rfl⟩
  · rintro ⟨hu, p, hp, hv, hw⟩
    exact ⟨e.u, hu, p, by simpa using hp, by cases e; simp_all⟩

/-- Enumerate all fixed-length lists over stored triples, allowing repetitions. -/
def lists (s : Finset MSTEdge) : Nat → Finset (List MSTEdge)
  | 0 => {[]}
  | k+1 => s.biUnion fun e => (lists s k).image (e :: ·)

/-- Fixed-length enumeration includes every valid competitor, including repeats. -/
theorem lists_mem (s : Finset MSTEdge) (k : Nat) (es : List MSTEdge) :
    es ∈ lists s k ↔ es.length = k ∧ ∀ e ∈ es, e ∈ s := by
  induction k generalizing es with
  | zero => cases es <;> simp [lists]
  | succ k ih =>
    cases es with
    | nil => simp [lists]
    | cons e es => simp [lists, ih, and_assoc, and_left_comm, and_comm]

/-- Decide minimum weight against every finite spanning-tree competitor. -/
def post (g : WeightedGraph) (es : List MSTEdge) : Prop :=
  tree g es ∧ ∀ other ∈ lists (choices g) (g.size - 1),
    tree g other → total_weight es ≤ total_weight other

/-- Enumerate all finite competitor lists for the executable output predicate. -/
instance postDecidable (g : WeightedGraph) (es : List MSTEdge) : Decidable (post g es) := by
  unfold post
  infer_instance

/-- Finite competitor enumeration preserves the unchanged global MST optimality. -/
theorem post_equiv (g : WeightedGraph) (es : List MSTEdge) (h : kruskal_mst_precond g) :
    post g es ↔ kruskal_mst_postcond g es h := by
  constructor
  · rintro ⟨ht, ho⟩
    refine ⟨(tree_equiv g h.1 es).mp ht, ?_⟩
    intro other ht'
    apply ho other
    · apply (lists_mem _ _ _).mpr
      exact ⟨ht'.1, fun e he => (choices_mem g e).mpr (ht'.2.1 e he)⟩
    · exact (tree_equiv g h.1 other).mpr ht'
  · rintro ⟨ht, ho⟩
    exact ⟨(tree_equiv g h.1 es).mpr ht,
      fun other _ ht' => ho other ((tree_equiv g h.1 other).mp ht')⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decide one supplied path certificate with original nonemptiness and endpoints. -/
def certificate (r : Nat → Nat → Prop) [DecidableRel r] (u v : Nat) (p : List Nat) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p ≠ [] ∧ p.IsChain r

/-- Finite path certificates have executable list-chain decisions. -/
instance certificateDecidable (r : Nat → Nat → Prop) [DecidableRel r]
    (u v : Nat) (p : List Nat) : Decidable (certificate r u v p) := by
  unfold certificate
  infer_instance

/-- The graph witness decision preserves each original path clause. -/
theorem graph_certificate_equiv (g : WeightedGraph) (u v : Nat) (p : List Nat) :
    certificate (graphEdge g) u v p ↔
      p.head? = some u ∧ p.getLast? = some v ∧ path_follows_graph g p := by
  simp only [certificate, path_follows_graph, ← graphEdge_equiv, indexed_chain, path]

/-- The tree witness decision preserves each original path clause. -/
theorem tree_certificate_equiv (es : List MSTEdge) (u v : Nat) (p : List Nat) :
    certificate (edges_contain es) u v p ↔
      p.head? = some u ∧ p.getLast? = some v ∧ path_follows_edges es p := by
  simp only [certificate, path_follows_edges, indexed_chain, path]

/-- Graph witnesses require the original graph input predicate and bounded endpoints. -/
def graphWitnessPre (g : WeightedGraph) (u v : Nat) : Prop :=
  pre g ∧ u < g.size ∧ v < g.size

/-- Decide each graph-witness input clause. -/
instance graphWitnessPreDecidable (g : WeightedGraph) (u v : Nat) :
    Decidable (graphWitnessPre g u v) := by
  unfold graphWitnessPre
  infer_instance

/-- Graph-witness inputs preserve the original graph predicate and endpoint bounds. -/
theorem graph_witness_pre_equiv (g : WeightedGraph) (u v : Nat) :
    graphWitnessPre g u v ↔ kruskal_mst_precond g ∧ u < g.size ∧ v < g.size := by
  rw [graphWitnessPre, pre_equiv]

/-- Tree witnesses require a spanning tree and bounded endpoints in a bounded graph. -/
def treeWitnessPre (g : WeightedGraph) (es : List MSTEdge) (u v : Nat) : Prop :=
  weightsBounded g ∧ wellFormed g ∧ g.size > 0 ∧ tree g es ∧ u < g.size ∧ v < g.size

/-- Decide each tree-witness input clause independently of directed connectivity. -/
instance treeWitnessPreDecidable (g : WeightedGraph) (es : List MSTEdge) (u v : Nat) :
    Decidable (treeWitnessPre g es u v) := by
  unfold treeWitnessPre
  infer_instance

/-- Tree-witness inputs match the semantic expansion of the SPARK declaration. -/
theorem tree_witness_pre_equiv (g : WeightedGraph) (es : List MSTEdge) (u v : Nat) :
    treeWitnessPre g es u v ↔
      g.well_formed ∧ g.weights_bounded ∧ g.size > 0 ∧
        is_spanning_tree g es ∧ u < g.size ∧ v < g.size := by
  constructor
  · rintro ⟨hb, hw, hn, ht, hu, hv⟩
    have hw' := (wellFormed_equiv g).mp hw
    exact ⟨hw', (weights_equiv g).mp hb, hn, (tree_equiv g hw' es).mp ht, hu, hv⟩
  · rintro ⟨hw, hb, hn, ht, hu, hv⟩
    exact ⟨(weights_equiv g).mpr hb, (wellFormed_equiv g).mpr hw, hn,
      (tree_equiv g hw es).mpr ht, hu, hv⟩

/-- Decode a weighted edge triple. -/
def decodeEdge (j : Lean.Json) : Except String MSTEdge := do
  let a ← j.getArr?
  if a.size != 3 then throw "expected edge triple"
  pure ⟨← natural a[0]!, ← natural a[1]!, ← integer a[2]!⟩

/-- Decode and decide a graph and its proposed spanning tree. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let rows ← (← (← j.getObjVal? "input").getObjVal? "adj").getArr?
  let adj ← rows.mapM fun row => do
    (← row.getArr?).mapM fun pair => do
      let a ← pair.getArr?
      if a.size != 2 then throw "expected adjacency pair"
      pure (← natural a[0]!, ← integer a[1]!)
  let output ← j.getObjVal? "candidate"
  let mode ← (← output.getObjVal? "mode").getStr?
  let es ← (← (← output.getObjVal? "edges").getArr?).toList.mapM decodeEdge
  let p ← (← (← output.getObjVal? "path").getArr?).toList.mapM natural
  let u ← natural (← output.getObjVal? "u")
  let v ← natural (← output.getObjVal? "v")
  let g : WeightedGraph := ⟨adj⟩
  let accepted := if mode == "tree" then decide (pre g)
    else if mode == "graph-path" then decide (graphWitnessPre g u v)
    else decide (treeWitnessPre g es u v)
  let result := if mode == "tree" then decide (post g es)
    else if mode == "graph-path" then decide (certificate (graphEdge g) u v p)
    else decide (certificate (edges_contain es) u v p)
  pure (verdict id accepted (if accepted then some result else none))

end DiffTest

/-- Interpret finite MST decisions with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
