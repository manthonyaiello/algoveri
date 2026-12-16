/-! Finite capacity matrices decide the original maximum-flow predicates. -/

namespace DiffTest

/-- Edges stored at a vertex, with array membership exposed as list membership. -/
def row (g : CapacityGraph) (u : Nat) : List (Nat × Int) :=
  (g.adj.getD u #[]).toList

/-- Decide the original edge relation by scanning its stored row. -/
def capacity (g : CapacityGraph) (u v : Nat) (c : Int) : Prop :=
  u < g.size ∧ (v, c) ∈ row g u

/-- The finite edge relation is the original relation. -/
theorem capacity_equiv (g : CapacityGraph) (u v : Nat) (c : Int) :
    capacity g u v c ↔ g.has_capacity u v c := by
  simp only [capacity, CapacityGraph.has_capacity, row, Array.mem_toList_iff]
  constructor
  · rintro ⟨hu, hp⟩; exact ⟨hu, (v, c), hp, rfl, rfl⟩
  · rintro ⟨hu, p, hp, hv, hc⟩
    exact ⟨hu, by simpa [← hv, ← hc] using hp⟩

/-- Finite input checks retain identical repeated edges as the original does. -/
def pre (g : CapacityGraph) (s t : Nat) : Prop :=
  (∀ u : Fin g.size,
    (∀ p ∈ row g u, p.1 < g.size) ∧
    (∀ p ∈ row g u, ∀ q ∈ row g u, p.1 = q.1 → p = q)) ∧
  (g.size ≤ 1000 ∧ ∀ u : Fin g.size, ∀ p ∈ row g u, 0 ≤ p.2 ∧ p.2 ≤ 100000) ∧
  s < g.size ∧ t < g.size ∧ s ≠ t

/-- Enumerate each finite row and each bounded vertex. -/
instance preDecidable (g : CapacityGraph) (s t : Nat) : Decidable (pre g s t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The finite precondition states exactly the original input predicate. -/
theorem pre_equiv (g : CapacityGraph) (s t : Nat) :
    pre g s t ↔ max_flow_value_precond g s t := by
  have hw : (∀ u : Fin g.size,
      (∀ p ∈ row g u, p.1 < g.size) ∧
      (∀ p ∈ row g u, ∀ q ∈ row g u, p.1 = q.1 → p = q)) ↔ g.well_formed := by
    simp only [CapacityGraph.well_formed, row, Array.mem_toList_iff]
    constructor
    · intro h u hu
      exact ⟨(h ⟨u, hu⟩).1, fun p q hp hq => (h ⟨u, hu⟩).2 p hp q hq⟩
    · intro h u
      exact ⟨(h u u.isLt).1, fun p hp q hq => (h u u.isLt).2 p q hp hq⟩
  have hb : (∀ u : Fin g.size, ∀ p ∈ row g u, 0 ≤ p.2 ∧ p.2 ≤ 100000) ↔
      ∀ u v c, g.has_capacity u v c → 0 ≤ c ∧ c ≤ 100000 := by
    constructor
    · intro h u v c hc
      obtain ⟨hu, hp⟩ := (capacity_equiv g u v c).mpr hc
      exact h ⟨u, hu⟩ (v, c) hp
    · intro h u p hp
      exact h u p.1 p.2 ((capacity_equiv g u p.1 p.2).mp ⟨u.isLt, hp⟩)
  change (_ ∧ (_ ∧ _) ∧ _) ↔ (_ ∧ (_ ∧ _) ∧ _)
  rw [hw, hb]

/-- Maximum natural capacity stored at a particular coordinate. -/
def edgeBound (g : CapacityGraph) (u v : Nat) : Nat :=
  ((row g u).map fun p => if p.1 = v then p.2.toNat else 0).foldr max 0

/-- Every stored capacity fits the coordinate's finite natural bound. -/
theorem capacity_bound (g : CapacityGraph) (u v : Nat) (c : Int)
    (hc : g.has_capacity u v c) : c.toNat ≤ edgeBound g u v := by
  obtain ⟨_, hp⟩ := (capacity_equiv g u v c).mpr hc
  unfold edgeBound
  have hm : c.toNat ∈ (row g u).map (fun p => if p.1 = v then p.2.toNat else 0) :=
    List.mem_map.mpr ⟨(v, c), hp, by simp⟩
  generalize (row g u).map (fun p => if p.1 = v then p.2.toNat else 0) = xs at *
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm
    simp only [List.foldr_cons]
    rcases hm with h | h
    · exact h ▸ Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

/-- A finite dependent matrix enumerates only the capacity range at each coordinate. -/
abbrev Matrix (g : CapacityGraph) :=
  (u : Fin g.size) → (v : Fin g.size) → Fin (edgeBound g u v + 1)

/-- Extend the finite matrix by zero to the original infinite flow domain. -/
def extend (g : CapacityGraph) (m : Matrix g) : FlowMap := fun u v =>
  if hu : u < g.size then
    if hv : v < g.size then (m ⟨u, hu⟩ ⟨v, hv⟩).val else 0
  else 0

/-- Positive flow on a stored coordinate is witnessed by a finite edge scan. -/
def fits (g : CapacityGraph) (u v : Nat) (amount : Int) : Prop :=
  ∃ p ∈ row g u, p.1 = v ∧ amount ≤ p.2

/-- Finite validity checks use the original conservation and value folds. -/
def valid (g : CapacityGraph) (m : Matrix g) (s t : Nat) : Prop :=
  (∀ u : Fin g.size, ∀ v : Fin g.size,
    (0 < extend g m u v → fits g u v (extend g m u v))) ∧
  (∀ u : Fin g.size, u.val ≠ s → u.val ≠ t →
    flow_in g (extend g m) u = flow_out g (extend g m) u)

/-- Every finite validity test is executable. -/
instance validDecidable (g : CapacityGraph) (m : Matrix g) (s t : Nat) :
    Decidable (valid g m s t) := by
  unfold valid fits
  infer_instance

/-- Extended matrices are always nonnegative. -/
theorem extend_nonneg (g : CapacityGraph) (m : Matrix g) (u v : Nat) :
    0 ≤ extend g m u v := by
  unfold extend
  split <;> (try split) <;> omega

/-- Finite validity is equivalent to validity of its zero extension. -/
theorem valid_equiv (g : CapacityGraph) (m : Matrix g) (s t : Nat) :
    valid g m s t ↔ is_valid_flow g (extend g m) s t := by
  constructor
  · rintro ⟨hc, hk⟩
    constructor
    · intro u v
      refine ⟨?_, extend_nonneg g m u v⟩
      intro hp
      have hu : u < g.size := by by_contra hn; simp [FlowMap.get, extend, hn] at hp
      have hv : v < g.size := by by_contra hn; simp [FlowMap.get, extend, hn] at hp
      obtain ⟨p, hm, he, hb⟩ := hc ⟨u, hu⟩ ⟨v, hv⟩ hp
      have hpair : (v, p.2) = p := Prod.ext he.symm rfl
      exact ⟨p.2, (capacity_equiv g u v p.2).mp ⟨hu, hpair ▸ hm⟩, hb⟩
    · intro u hu hs ht; exact hk ⟨u, hu⟩ hs ht
  · rintro ⟨hc, hk⟩
    constructor
    · intro u v hp
      obtain ⟨c, he, hb⟩ := (hc u v).1 hp
      obtain ⟨_, hm⟩ := (capacity_equiv g u v c).mpr he
      exact ⟨(v, c), hm, rfl, hb⟩
    · intro u hs ht; exact hk u u.isLt hs ht

/-- Valid infinite flows vanish outside the finite vertex square. -/
theorem outside_zero (g : CapacityGraph) (f : FlowMap) (s t : Nat)
    (hw : g.well_formed) (hf : is_valid_flow g f s t) (u v : Nat)
    (hout : ¬(u < g.size ∧ v < g.size)) : f u v = 0 := by
  have hn := (hf.1 u v).2
  change 0 ≤ f u v at hn
  by_contra hz
  have hp : f.get u v > 0 := by change f u v > 0; omega
  obtain ⟨c, hc, _⟩ := (hf.1 u v).1 hp
  obtain ⟨hu, p, hm, hv, _⟩ := hc
  exact hout ⟨hu, hv ▸ (hw u hu).1 p hm⟩

/-- Encode every valid flow into the finite dependent matrix. -/
def encode (g : CapacityGraph) (f : FlowMap) (s t : Nat)
    (hf : is_valid_flow g f s t) : Matrix g := fun u v =>
  ⟨(f u v).toNat, by
    have hn := (hf.1 u v).2
    change 0 ≤ f u v at hn
    by_cases hp : f.get u v > 0
    · obtain ⟨c, hc, hb⟩ := (hf.1 u v).1 hp
      change f u v ≤ c at hb
      have h := (Int.toNat_le_toNat hb).trans (capacity_bound g u v c hc)
      omega
    · change ¬ f u v > 0 at hp
      have hz : f u v = 0 := by omega
      simp [hz]⟩

/-- Encoding and extending a valid flow preserves every coordinate. -/
theorem extend_encode (g : CapacityGraph) (f : FlowMap) (s t : Nat)
    (hw : g.well_formed) (hf : is_valid_flow g f s t) :
    extend g (encode g f s t hf) = f := by
  funext u v
  by_cases hu : u < g.size
  · by_cases hv : v < g.size
    · have hn := (hf.1 u v).2
      change 0 ≤ f u v at hn
      simp [extend, encode, hu, hv, Int.toNat_of_nonneg hn]
    · simp [extend, hu, hv, outside_zero g f s t hw hf u v (by omega)]
  · simp [extend, hu, outside_zero g f s t hw hf u v (by omega)]

/-- Decide attainment and maximality by enumerating all finite capacity matrices. -/
def post (g : CapacityGraph) (s t : Nat) (result : Int) : Prop :=
  ∃ m : Matrix g, valid g m s t ∧ flow_val g (extend g m) s = result ∧
    ∀ other : Matrix g, valid g other s t → flow_val g (extend g other) s ≤ result

/-- Both flow quantifiers range over explicit finite products. -/
instance postDecidable (g : CapacityGraph) (s t : Nat) (result : Int) :
    Decidable (post g s t result) := by
  unfold post
  infer_instance

/-- Finite matrix enumeration is equivalent to the original infinite-flow contract. -/
theorem post_equiv (g : CapacityGraph) (s t : Nat) (result : Int)
    (h : max_flow_value_precond g s t) :
    post g s t result ↔ max_flow_value_postcond g s t result h := by
  constructor
  · rintro ⟨m, hm, hv, hmax⟩
    refine ⟨extend g m, ⟨(valid_equiv g m s t).mp hm, ?_⟩, hv⟩
    intro f hf
    have he := extend_encode g f s t h.1 hf
    have hm' : valid g (encode g f s t hf) s t := by
      rw [valid_equiv, he]; exact hf
    have hb := hmax (encode g f s t hf) hm'
    simpa [he, hv] using hb
  · rintro ⟨f, ⟨hf, hmax⟩, hv⟩
    have he := extend_encode g f s t h.1 hf
    refine ⟨encode g f s t hf, ?_, by simpa [he] using hv, ?_⟩
    · rw [valid_equiv, he]; exact hf
    · intro other ho
      have hb := hmax (extend g other) ((valid_equiv g other s t).mp ho)
      simpa [hv] using hb

/-- Extend a supplied finite matrix by zero outside the graph's vertex square. -/
def rawFlow (g : CapacityGraph) (a : List (List Int)) : FlowMap := fun u v =>
  if u < g.size ∧ v < g.size then (a.getD u []).getD v 0 else 0

/-- Decide validity of an arbitrary signed supplied flow, including capacity violations. -/
def rawValid (g : CapacityGraph) (s t : Nat) (a : List (List Int)) : Prop :=
  (∀ u v : Fin g.size,
    0 ≤ rawFlow g a u v ∧ (rawFlow g a u v > 0 →
      ∃ p ∈ row g u, p.1 = v.val ∧ rawFlow g a u v ≤ p.2)) ∧
  (∀ u : Fin g.size, u.val ≠ s → u.val ≠ t →
    flow_in g (rawFlow g a) u = flow_out g (rawFlow g a) u)

/-- Execute the finite capacity, sign and conservation checks. -/
instance rawValidDecidable (g : CapacityGraph) (s t : Nat) (a : List (List Int)) :
    Decidable (rawValid g s t a) := by
  unfold rawValid
  infer_instance

/-- Finite validity is precisely original validity of the supplied zero extension. -/
theorem raw_valid_equiv (g : CapacityGraph) (s t : Nat) (a : List (List Int)) :
    rawValid g s t a ↔ is_valid_flow g (rawFlow g a) s t := by
  constructor
  · rintro ⟨hc, hk⟩
    constructor
    · intro u v
      by_cases hu : u < g.size
      · by_cases hv : v < g.size
        · obtain ⟨hn, hp⟩ := hc ⟨u, hu⟩ ⟨v, hv⟩
          refine ⟨?_, hn⟩
          intro hpos
          obtain ⟨p, hm, he, hb⟩ := hp hpos
          exact ⟨p.2, ⟨hu, p, by simpa [row] using hm, he, rfl⟩, hb⟩
        · simp [FlowMap.get, rawFlow, hv]
      · simp [FlowMap.get, rawFlow, hu]
    · intro u hu hs ht
      exact hk ⟨u, hu⟩ hs ht
  · rintro ⟨hc, hk⟩
    constructor
    · intro u v
      refine ⟨(hc u v).2, ?_⟩
      intro hp
      obtain ⟨c, ⟨hu, p, hm, he, hw⟩, hb⟩ := (hc u v).1 hp
      exact ⟨p, by simpa [row] using hm, he, by simpa only [FlowMap.get, hw] using hb⟩
    · intro u hs ht
      exact hk u u.isLt hs ht

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (g : CapacityGraph) (s t : Nat) (result : Int) (a : List (List Int)) (competitor : Bool) : Prop :=
  rawValid g s t a ∧
    (if competitor then flow_val g (rawFlow g a) s ≤ result else flow_val g (rawFlow g a) s = result)

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (g : CapacityGraph) (s t : Nat) (result : Int) (a : List (List Int)) (competitor : Bool) : Decidable (certificate g s t result a competitor) := by
  unfold certificate
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (g : CapacityGraph) (s t : Nat) (result : Int) (a : List (List Int)) (competitor : Bool) :
    certificate g s t result a competitor ↔ is_valid_flow g (rawFlow g a) s t ∧
      (if competitor then flow_val g (rawFlow g a) s ≤ result else flow_val g (rawFlow g a) s = result) := by
  exact and_congr (raw_valid_equiv g s t a) Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode the stored adjacency arrays without normalizing duplicate edges. -/
def graph (j : Lean.Json) : Except String CapacityGraph := do
  let rows ← j.getArr?
  let adj ← rows.mapM fun r => do
    let edges ← r.getArr?
    edges.mapM fun edge => do
      let pair ← edge.getArr?
      if pair.size != 2 then throw "expected target and capacity"
      pure (← natural pair[0]!, ← integer pair[1]!)
  pure ⟨adj⟩

/-- Decode one scalar candidate and decide the original input and output predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let g ← graph (← input.getObjVal? "adj")
  let s ← natural (← input.getObjVal? "s")
  let t ← natural (← input.getObjVal? "t")
  let result ← integer (← j.getObjVal? "candidate")
  let accepted := decide (pre g s t)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post g s t result))
    | .ok supplied => do
      let a ← (← supplied.getArr?).toList.mapM fun r => do
        (← r.getArr?).toList.mapM integer
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate g s t result a (kind == "lemma")))
  pure (verdict id true (some checked))

end DiffTest

/-- Interpret the finite maximum-flow judge with per-case exception boundaries. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
