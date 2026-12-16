/-! Finite flow tables for the unchanged maximum-flow contracts. -/

namespace DiffTest

/-- Stored outgoing edges as a finite list. -/
def row (g : CapacityGraph) (u : Nat) := (g.adj.getD u #[]).toList

/-- Finite well-formedness, capacity and endpoint checks. -/
def pre (g : CapacityGraph) (s t : Nat) : Prop :=
  (∀ u : Fin g.size,
    (∀ p ∈ row g u, p.1 < g.size) ∧
    (∀ p ∈ row g u, ∀ q ∈ row g u, p.1 = q.1 → p = q)) ∧
  (g.size ≤ 1000 ∧ ∀ u : Fin g.size, ∀ p ∈ row g u,
    0 ≤ p.2 ∧ p.2 ≤ 100000) ∧ s < g.size ∧ t < g.size ∧ s ≠ t

/-- Decide the finite input predicate. -/
instance preDecidable (g : CapacityGraph) (s t : Nat) : Decidable (pre g s t) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∧ _) ∧ _ ∧ _ ∧ _))

/-- The finite precondition is exactly the original input predicate. -/
theorem pre_equiv (g : CapacityGraph) (s t : Nat) :
    pre g s t ↔ max_flow_value_precond g s t := by
  constructor
  · rintro ⟨hw, ⟨hn, hc⟩, hs, ht, hst⟩
    refine ⟨?_, ⟨hn, ?_⟩, hs, ht, hst⟩
    · intro u hu
      have hh := hw ⟨u, hu⟩
      refine ⟨?_, ?_⟩
      · intro p hp
        exact hh.1 p (by simpa [row] using hp)
      · intro p q hp hq heq
        exact hh.2 p (by simpa [row] using hp) q (by simpa [row] using hq) heq
    · intro u v c h
      rcases h with ⟨hu, p, hp, hv, hcap⟩
      subst v; subst c
      exact hc ⟨u, hu⟩ p (by simpa [row] using hp)
  · rintro ⟨hw, ⟨hn, hc⟩, hs, ht, hst⟩
    refine ⟨?_, ⟨hn, ?_⟩, hs, ht, hst⟩
    · intro u
      have hh := hw u.val u.isLt
      refine ⟨?_, ?_⟩
      · intro p hp
        exact hh.1 p (by simpa [row] using hp)
      · intro p hp q hq heq
        exact hh.2 p q (by simpa [row] using hp) (by simpa [row] using hq) heq
    · intro u p hp
      exact hc u p.1 p.2 ⟨u.isLt, p, by simpa [row] using hp, rfl, rfl⟩

/-- Largest nonnegative capacity stored for a specified target. -/
def edgeBound : List (Nat × Int) → Nat → Nat
  | [], _ => 0
  | p :: ps, v => if p.1 = v then max p.2.toNat (edgeBound ps v) else edgeBound ps v

/-- Every stored capacity is bounded by its target's finite bound. -/
theorem edgeBound_mem (ps : List (Nat × Int)) (p : Nat × Int)
    (hp : p ∈ ps) : p.2.toNat ≤ edgeBound ps p.1 := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst p
      simp [edgeBound]
    · have hle := ih h
      simp only [edgeBound]
      split <;> omega

/-- Bounded integer coordinates for every ordered pair of vertices. -/
abbrev Table (g : CapacityGraph) :=
  (u v : Fin g.size) → Fin (edgeBound (row g u) v + 1)

/-- Extend a finite table by zero on every pair outside the vertex set. -/
def expand (g : CapacityGraph) (a : Table g) : FlowMap := fun u v =>
  if hu : u < g.size then
    if hv : v < g.size then ((a ⟨u, hu⟩ ⟨v, hv⟩).val : Int) else 0
  else 0

/-- Decide capacity constraints and conservation on finite vertex pairs. -/
def valid (g : CapacityGraph) (s t : Nat) (a : Table g) : Prop :=
  (∀ u v : Fin g.size,
    (expand g a u v > 0 → ∃ p ∈ row g u,
      p.1 = v.val ∧ expand g a u v ≤ p.2)) ∧
  ∀ u : Fin g.size, u.val ≠ s → u.val ≠ t →
    flow_in g (expand g a) u = flow_out g (expand g a) u

/-- Compute the finite validity predicate. -/
instance validDecidable (g : CapacityGraph) (s t : Nat) (a : Table g) :
    Decidable (valid g s t a) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop)))

/-- Finite validity agrees with the original predicate on expanded tables. -/
theorem valid_equiv (g : CapacityGraph) (s t : Nat) (a : Table g) :
    valid g s t a ↔ is_valid_flow g (expand g a) s t := by
  constructor
  · rintro ⟨hc, hk⟩
    refine ⟨?_, fun u hu => hk ⟨u, hu⟩⟩
    intro u v
    refine ⟨?_, ?_⟩
    · intro hpos
      have hu : u < g.size := by by_contra h; simp [FlowMap.get, expand, h] at hpos
      have hv : v < g.size := by by_contra h; simp [FlowMap.get, expand, hu, h] at hpos
      rcases hc ⟨u, hu⟩ ⟨v, hv⟩ hpos with ⟨p, hp, hvp, hle⟩
      exact ⟨p.2, ⟨hu, p, by simpa [row] using hp, hvp, rfl⟩, hle⟩
    · simp only [FlowMap.get, expand]
      split <;> first | split <;> omega | omega
  · rintro ⟨hc, hk⟩
    refine ⟨?_, fun u => hk u u.isLt⟩
    intro u v hpos
    rcases (hc u v).1 hpos with ⟨c, ⟨_, p, hp, hv, hcap⟩, hle⟩
    exact ⟨p, by simpa [row] using hp, hv, by simpa [FlowMap.get, hcap] using hle⟩

/-- A valid flow has no nonzero coordinates outside the finite vertex set. -/
theorem support_bound (g : CapacityGraph) (f : FlowMap)
    (hw : g.well_formed) (hc : g.respects_capacity f) (u v : Nat)
    (h : f u v ≠ 0) : u < g.size ∧ v < g.size := by
  have hpos : f.get u v > 0 := by have := (hc u v).2; unfold FlowMap.get at *; omega
  rcases (hc u v).1 hpos with ⟨c, ⟨hu, p, hp, hv, _⟩, _⟩
  exact ⟨hu, hv ▸ (hw u hu).1 p hp⟩

/-- A valid flow coordinate fits the finite capacity bound. -/
theorem coordinate_bound (g : CapacityGraph) (f : FlowMap)
    (hc : g.respects_capacity f) (u v : Fin g.size) :
    (f u v).toNat < edgeBound (row g u) v + 1 := by
  by_cases hpos : f.get u v > 0
  · rcases (hc u v).1 hpos with ⟨c, ⟨_, p, hp, hv, hcap⟩, hle⟩
    have hb := edgeBound_mem (row g u) p (by simpa [row] using hp)
    have hn := Int.toNat_le_toNat hle
    rw [hcap] at hb
    rw [hv] at hb
    unfold FlowMap.get at hn
    omega
  · unfold FlowMap.get at hpos
    have := (hc u v).2
    unfold FlowMap.get at this
    have hz : f u v = 0 := by omega
    simp [hz]

/-- Encode a valid original flow into bounded finite coordinates. -/
def compress (g : CapacityGraph) (f : FlowMap) (hc : g.respects_capacity f) : Table g :=
  fun u v => ⟨(f u v).toNat, coordinate_bound g f hc u v⟩

/-- Expanding a compressed valid flow preserves every coordinate. -/
theorem expand_compress (g : CapacityGraph) (f : FlowMap)
    (hw : g.well_formed) (hc : g.respects_capacity f) :
    expand g (compress g f hc) = f := by
  funext u v
  by_cases hu : u < g.size
  · by_cases hv : v < g.size
    · have hn := (hc u v).2
      simpa [expand, compress, hu, hv, FlowMap.get] using Int.toNat_of_nonneg hn
    · have hz : f u v = 0 := by
        by_contra h
        exact hv (support_bound g f hw hc u v h).2
      simp [expand, hu, hv, hz]
  · have hz : f u v = 0 := by
      by_contra h
      exact hu (support_bound g f hw hc u v h).1
    simp [expand, hu, hz]

/-- Decide attainment of the candidate and maximality over finite valid flows. -/
def post (g : CapacityGraph) (s t : Nat) (result : Int) : Prop :=
  (∃ a : Table g, valid g s t a ∧ flow_val g (expand g a) s = result) ∧
  ∀ a : Table g, valid g s t a → result ≥ flow_val g (expand g a) s

/-- Enumerate the finite coordinate product for the output predicate. -/
instance postDecidable (g : CapacityGraph) (s t : Nat) (result : Int) :
    Decidable (post g s t result) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop)))

/-- The finite output predicate is equivalent for every valid original input. -/
theorem post_equiv (g : CapacityGraph) (s t : Nat) (result : Int)
    (h : max_flow_value_precond g s t) :
    post g s t result ↔ max_flow_value_postcond g s t result h := by
  constructor
  · rintro ⟨⟨a, ha, heq⟩, hmax⟩
    refine ⟨expand g a, ⟨(valid_equiv g s t a).mp ha, ?_⟩, heq⟩
    intro f hf
    let b := compress g f hf.1
    have hb : expand g b = f := expand_compress g f h.1 hf.1
    have hv : valid g s t b := (valid_equiv g s t b).mpr (hb ▸ hf)
    simpa [heq, hb] using hmax b hv
  · rintro ⟨f, ⟨hf, hm⟩, heq⟩
    let a := compress g f hf.1
    have ha : expand g a = f := expand_compress g f h.1 hf.1
    refine ⟨⟨a, (valid_equiv g s t a).mpr (ha ▸ hf), by simpa [ha]⟩, ?_⟩
    intro b hb
    simpa [heq] using hm (expand g b) ((valid_equiv g s t b).mp hb)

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

/-- Decode one adjacency-list edge. -/
def edge (j : Lean.Json) : Except String (Nat × Int) := do
  let a ← j.getArr?
  if a.size != 2 then throw "expected target and capacity"
  pure (← natural a[0]!, ← integer a[1]!)

/-- Decode a graph and candidate, then decide both original contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let adj ← (← (← input.getObjVal? "adj").getArr?).mapM fun r => do
    (← r.getArr?).mapM edge
  let g : CapacityGraph := ⟨adj⟩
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

/-- Interpret maximum-flow decisions with the shared case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
