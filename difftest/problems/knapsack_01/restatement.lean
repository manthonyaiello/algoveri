/-! Finite attainable weight/value states for the original knapsack contracts. -/

namespace DiffTest

/-- Collect attainable weight/value pairs, merging duplicate states. -/
def outcomes : List Nat → List Nat → Finset (Nat × Nat)
  | w :: ws, v :: vs => outcomes ws vs ∪ (outcomes ws vs).image
      (fun p => (w + p.1, v + p.2))
  | _, _ => {(0, 0)}

/-- Each finite state corresponds exactly to a Boolean selection of the input length. -/
theorem outcomes_spec (ws vs : List Nat) (h : ws.length = vs.length) (p : Nat × Nat) :
    p ∈ outcomes ws vs ↔ ∃ s : List Bool, s.length = ws.length ∧
      total_weight s ws = p.1 ∧ total_value s vs = p.2 := by
  induction ws generalizing vs p with
  | nil =>
    cases vs with
    | nil => simp [outcomes, total_weight, total_value, Prod.ext_iff, eq_comm]
    | cons v vs => simp at h
  | cons w ws ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      have ht : ws.length = vs.length := Nat.succ.inj h
      constructor
      · intro hp
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨s, hs, hw, hv⟩ := (ih vs ht p).mp hp
          exact ⟨false :: s, by simp [hs], by simpa [total_weight] using hw,
            by simpa [total_value] using hv⟩
        · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hp
          obtain ⟨s, hs, hw, hv⟩ := (ih vs ht q).mp hq
          refine ⟨true :: s, by simp [hs], ?_, ?_⟩
          · simpa [total_weight, hw] using congrArg Prod.fst heq
          · simpa [total_value, hv] using congrArg Prod.snd heq
      · rintro ⟨s, hs, hw, hv⟩
        cases s with
        | nil => simp at hs
        | cons b bs =>
          have hl : bs.length = ws.length := Nat.succ.inj hs
          have hm := (ih vs ht (total_weight bs ws, total_value bs vs)).mpr
            ⟨bs, hl, rfl, rfl⟩
          cases b with
          | false =>
            apply Finset.mem_union_left
            have heq : (total_weight bs ws, total_value bs vs) = p := by
              apply Prod.ext
              · simpa [total_weight] using hw
              · simpa [total_value] using hv
            simpa [heq] using hm
          | true =>
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨_, hm, ?_⟩
            apply Prod.ext
            · simpa [total_weight] using hw
            · simpa [total_value] using hv

/-- Decide equality of the two item counts. -/
def pre (ws vs : List Nat) (_capacity : Nat) : Prop := ws.length = vs.length

/-- Compute the original input predicate. -/
instance preDecidable (ws vs : List Nat) (capacity : Nat) : Decidable (pre ws vs capacity) :=
  inferInstanceAs (Decidable (ws.length = vs.length))

/-- Decide optimality and attainability over the finite state set. -/
def post (ws vs : List Nat) (capacity result : Nat) : Prop :=
  (∀ p ∈ outcomes ws vs, p.1 ≤ capacity → p.2 ≤ result) ∧
  (∃ p ∈ outcomes ws vs, p.1 ≤ capacity ∧ p.2 = result)

/-- Compute both finite output clauses. -/
instance postDecidable (ws vs : List Nat) (capacity result : Nat) :
    Decidable (post ws vs capacity result) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop)))

/-- The finite precondition is the unchanged original predicate. -/
theorem pre_equiv (ws vs : List Nat) (capacity : Nat) :
    pre ws vs capacity ↔ knapsack_01_precond ws vs capacity := Iff.rfl

/-- Finite attainable states decide both original quantifiers without a length restriction. -/
theorem post_equiv (ws vs : List Nat) (capacity result : Nat)
    (h : knapsack_01_precond ws vs capacity) :
    post ws vs capacity result ↔ knapsack_01_postcond ws vs capacity result h := by
  constructor
  · rintro ⟨upper, witness⟩
    constructor
    · intro s hs
      exact upper (total_weight s ws, total_value s vs)
        ((outcomes_spec ws vs h _).mpr ⟨s, hs.1, rfl, rfl⟩) hs.2
    · obtain ⟨p, hp, hc, hr⟩ := witness
      obtain ⟨s, hl, hw, hv⟩ := (outcomes_spec ws vs h p).mp hp
      exact ⟨s, ⟨hl, by simpa [hw] using hc⟩, hv.trans hr⟩
  · rintro ⟨upper, s, hs, hr⟩
    constructor
    · intro p hp hc
      obtain ⟨t, hl, hw, hv⟩ := (outcomes_spec ws vs h p).mp hp
      simpa [hv] using upper t ⟨hl, by simpa [hw] using hc⟩
    · exact ⟨(total_weight s ws, total_value s vs),
        (outcomes_spec ws vs h _).mpr ⟨s, hs.1, rfl, rfl⟩, hs.2, hr⟩

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (w v : List Nat) (cap result : Nat) (selected : List Bool) (competitor : Bool) : Prop :=
  is_valid_strategy selected w cap ∧
    (if competitor then total_value selected v ≤ result else total_value selected v = result)

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (w v : List Nat) (cap result : Nat) (selected : List Bool) (competitor : Bool) : Decidable (certificate w v cap result selected competitor) := by
  unfold certificate is_valid_strategy
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (w v : List Nat) (cap result : Nat) (selected : List Bool) (competitor : Bool) :
    certificate w v cap result selected competitor ↔ is_valid_strategy selected w cap ∧
      (if competitor then total_value selected v ≤ result else total_value selected v = result) := by
  rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one candidate and independently decide its input and output predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let ws ← (← (← input.getObjVal? "weights").getArr?).toList.mapM natural
  let vs ← (← (← input.getObjVal? "values").getArr?).toList.mapM natural
  let capacity ← natural (← input.getObjVal? "capacity")
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre ws vs capacity)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post ws vs capacity result))
    | .ok supplied => do
      let selected ← (← supplied.getArr?).toList.mapM Lean.Json.getBool?
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate ws vs capacity result selected (kind == "lemma")))
  pure (verdict id true (some checked))

end DiffTest

/-- Interpret candidate cases through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
