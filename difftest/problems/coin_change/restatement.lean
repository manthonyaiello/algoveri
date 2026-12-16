/-! Finite decisions of the unchanged coin-change contracts. -/

namespace DiffTest

/-- Replace unrestricted list indices with element membership. -/
theorem indexed_all_iff {α : Type} (xs : List α) (d : α) (p : α → Prop) :
    (∀ i, i < xs.length → p (xs.getD i d)) ↔ ∀ x ∈ xs, p x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    constructor
    · intro h x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using h 0 (by simp)
      · apply ih.mp ?_ x hx
        intro i hi
        simpa using h (i + 1) (by simpa using Nat.succ_lt_succ hi)
    · intro h i hi
      cases i with
      | zero => simpa using h a (by simp)
      | succ i =>
        have ht : ∀ x ∈ xs, p x := fun x hx => h x (by simp [hx])
        exact (by simpa using ih.mpr ht i (by simpa using hi))

/-- Decide the original length, amount and positive-denomination restrictions. -/
def pre (coins : List Nat) (amount : Nat) : Prop :=
  coins.length > 0 ∧ coins.length ≤ 100 ∧ amount ≤ 10000 ∧
    ∀ c ∈ coins, c > 0 ∧ c ≤ 10000

/-- Compute the finite input predicate. -/
instance preDecidable (coins : List Nat) (amount : Nat) : Decidable (pre coins amount) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ∀ c ∈ coins, _))

/-- The executable precondition preserves every original conjunct. -/
theorem pre_equiv (coins : List Nat) (amount : Nat) :
    pre coins amount ↔ coin_change_precond coins amount := by
  unfold pre coin_change_precond
  rw [indexed_all_iff coins 0 (fun c => c > 0 ∧ c ≤ 10000)]

/-- Normalize the original list conversion to an explicit natural-number map. -/
theorem to_int_eq (coins : List Nat) :
    listNatToInt coins = coins.map (fun (n : Nat) => (n : Int)) := by
  induction coins with
  | nil => rfl
  | cons c cs ih =>
    simpa [listNatToInt, List.map, List.flatMap] using congrArg (List.cons (c : Int)) ih

/-- Move an initial accumulator outside an additive fold. -/
theorem fold_add {α : Type} (xs : List α) (f : α → Int) (a : Int) :
    xs.foldl (fun acc x => acc + f x) a =
      a + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + f x), ih (0 + f x)]
    ring

/-- Unfold one term of the original weighted fold. -/
theorem amount_cons (x : Int) (xs : List Int) (c : Nat) (cs : List Nat) :
    total_amount (x :: xs) (listNatToInt (c :: cs)) =
      x * (c : Int) + total_amount xs (listNatToInt cs) := by
  simp only [total_amount, to_int_eq, List.map_cons, List.zip_cons_cons,
    List.foldl_cons]
  simpa only [zero_add] using
    (fold_add (xs.zip (cs.map (fun (n : Nat) => (n : Int))))
      (fun pair => pair.1 * pair.2) (x * (c : Int)))

/-- Positive denominations bound every nonnegative count by its weighted sum. -/
theorem weighted_bounds (xs : List Int) (coins : List Nat)
    (lengths : xs.length = coins.length)
    (nonneg : ∀ x ∈ xs, 0 ≤ x) (positive : ∀ c ∈ coins, 0 < c) :
    0 ≤ total_amount xs (listNatToInt coins) ∧
      ∀ x ∈ xs, x ≤ total_amount xs (listNatToInt coins) := by
  induction xs generalizing coins with
  | nil => simp [total_amount]
  | cons x xs ih =>
    cases coins with
    | nil => simp at lengths
    | cons c cs =>
      have hx : 0 ≤ x := nonneg x (by simp)
      have hc : (1 : Int) ≤ (c : Int) := by
        exact_mod_cast positive c (by simp)
      have tail := ih cs (by simpa using lengths)
        (fun y hy => nonneg y (by simp [hy]))
        (fun d hd => positive d (by simp [hd]))
      rw [amount_cons]
      have hproduct : x ≤ x * (c : Int) := by nlinarith
      constructor
      · nlinarith [tail.1]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · linarith [tail.1]
        · have := tail.2 y hy
          linarith

/-- Enumerate each integer between zero and the natural bound. -/
def entries (bound : Nat) : List Int :=
  (List.range (bound + 1)).map (fun (n : Nat) => (n : Int))

/-- Entry enumeration has exactly the stated integer bounds. -/
theorem entries_mem (bound : Nat) (x : Int) :
    x ∈ entries bound ↔ 0 ≤ x ∧ x ≤ (bound : Int) := by
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    have hn := List.mem_range.mp hn
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn, hb⟩
    apply List.mem_map.mpr
    exact ⟨x.toNat, List.mem_range.mpr (by omega), by omega⟩

/-- Enumerate all fixed-length integer vectors with entries from zero to bound. -/
def vectors : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | n + 1, bound =>
    (vectors n bound).flatMap fun tail =>
      (entries bound).map fun x => x :: tail

/-- Enumeration membership states exactly the length and entry bounds. -/
theorem vectors_mem (n bound : Nat) (xs : List Int) :
    xs ∈ vectors n bound ↔
      xs.length = n ∧ ∀ x ∈ xs, 0 ≤ x ∧ x ≤ (bound : Int) := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [vectors]
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons x xs =>
      simp [vectors, List.mem_flatMap, entries_mem, ih, and_assoc, and_left_comm, and_comm]

/-- Decide the original validity predicate using finite element membership. -/
def valid (counts : List Int) (coins : List Nat) (amount : Nat) : Prop :=
  counts.length = coins.length ∧ (∀ x ∈ counts, 0 ≤ x) ∧
    total_amount counts (listNatToInt coins) = (amount : Int)

/-- Compute validity for a concrete count vector. -/
instance validDecidable (counts : List Int) (coins : List Nat) (amount : Nat) :
    Decidable (valid counts coins amount) :=
  inferInstanceAs (Decidable (_ ∧ (∀ x ∈ counts, _) ∧ _))

/-- Finite validity agrees with the original weighted-sum definition. -/
theorem valid_equiv (counts : List Int) (coins : List Nat) (amount : Nat) :
    valid counts coins amount ↔
      is_valid_change counts (listNatToInt coins) (amount : Int) := by
  simp only [valid, is_valid_change, to_int_eq, List.length_map, indexed_all_iff]

/-- Every original valid change is present in the finite enumeration. -/
theorem valid_mem (counts : List Int) (coins : List Nat) (amount : Nat)
    (h : coin_change_precond coins amount) (v : valid counts coins amount) :
    counts ∈ vectors coins.length amount := by
  have hp := (pre_equiv coins amount).mpr h
  have bounds := weighted_bounds counts coins v.1 v.2.1
    (fun c hc => (hp.2.2.2 c hc).1)
  apply (vectors_mem _ _ _).mpr
  refine ⟨v.1, ?_⟩
  intro x hx
  exact ⟨v.2.1 x hx, by simpa [v.2.2] using bounds.2 x hx⟩

/-- Restrict the original existential and universal contracts to bounded vectors. -/
def post (coins : List Nat) (amount : Nat) (result : Int) : Prop :=
  (result ≠ -1 →
    (∃ counts ∈ vectors coins.length amount,
      valid counts coins amount ∧ total_coins counts = result) ∧
    (∀ counts ∈ vectors coins.length amount,
      valid counts coins amount → total_coins counts ≥ result)) ∧
  (result = -1 → ∀ counts ∈ vectors coins.length amount,
    valid counts coins amount → False)

/-- Compute the candidate predicate by enumerating bounded vectors. -/
instance postDecidable (coins : List Nat) (amount : Nat) (result : Int) :
    Decidable (post coins amount result) :=
  inferInstanceAs (Decidable ((_ → (∃ counts ∈ vectors coins.length amount, _) ∧
    (∀ counts ∈ vectors coins.length amount, _)) ∧
    (_ → ∀ counts ∈ vectors coins.length amount, _)))

/-- Finite decisions preserve both branches of the original postcondition. -/
theorem post_equiv (coins : List Nat) (amount : Nat) (result : Int)
    (h : coin_change_precond coins amount) :
    post coins amount result ↔ coin_change_postcond coins amount result h := by
  constructor
  · rintro ⟨yes, no⟩
    constructor
    · intro hr
      obtain ⟨⟨counts, _, hv, he⟩, lower⟩ := yes hr
      refine ⟨⟨counts, (valid_equiv _ _ _).mp hv, he⟩, ?_⟩
      intro other ho
      have hv := (valid_equiv _ _ _).mpr ho
      exact lower other (valid_mem other coins amount h hv) hv
    · intro hr counts hc
      have hv := (valid_equiv _ _ _).mpr hc
      exact no hr counts (valid_mem counts coins amount h hv) hv
  · rintro ⟨yes, no⟩
    constructor
    · intro hr
      obtain ⟨⟨counts, hv, he⟩, lower⟩ := yes hr
      have hv' := (valid_equiv _ _ _).mpr hv
      refine ⟨⟨counts, valid_mem counts coins amount h hv', hv', he⟩, ?_⟩
      intro other _ ho
      exact lower other ((valid_equiv _ _ _).mp ho)
    · intro hr counts _ hc
      exact no hr counts ((valid_equiv _ _ _).mp hc)

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (coins : List Nat) (amount : Nat) (result : Int) (counts : List Int) (competitor : Bool) : Prop :=
  valid counts coins amount ∧ (if competitor then result ≠ -1 ∧ total_coins counts ≥ result
    else total_coins counts = result)

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (coins : List Nat) (amount : Nat) (result : Int) (counts : List Int) (competitor : Bool) : Decidable (certificate coins amount result counts competitor) := by
  unfold certificate
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (coins : List Nat) (amount : Nat) (result : Int) (counts : List Int) (competitor : Bool) :
    certificate coins amount result counts competitor ↔ is_valid_change counts (listNatToInt coins) (amount : Int) ∧
      (if competitor then result ≠ -1 ∧ total_coins counts ≥ result else total_coins counts = result) := by
  exact and_congr (valid_equiv counts coins amount) Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one candidate and decide the two finite contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let coins ← (← (← input.getObjVal? "coins").getArr?).toList.mapM natural
  let amount ← natural (← input.getObjVal? "amount")
  let result ← integer (← j.getObjVal? "candidate")
  let accepted := decide (pre coins amount)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post coins amount result))
    | .ok supplied => do
      let counts ← (← supplied.getArr?).toList.mapM integer
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate coins amount result counts (kind == "lemma")))
  pure (verdict id true (some checked))

end DiffTest

/-- Interpret the coin-change judge through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
