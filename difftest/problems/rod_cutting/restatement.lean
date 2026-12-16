/-! Finite decisions for the unchanged rod-cutting contracts. -/

namespace DiffTest

/-- Decide the price bound over the list's finite index type. -/
def pre (n : Nat) (prices : List Nat) : Prop :=
  prices.length ≥ n ∧ n ≤ 1000 ∧
    ∀ i : Fin prices.length, prices.getD i.val 0 ≤ 10000

/-- Compute the finite precondition. -/
instance preDecidable (n : Nat) (prices : List Nat) : Decidable (pre n prices) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ : Fin prices.length, _))

/-- Enumerate positive ordered compositions with at most fuel pieces. -/
def compositions : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | fuel + 1, n => (if n = 0 then [[]] else []) ++
      (List.range n).flatMap (fun i =>
        (compositions fuel (n - (i + 1))).map (fun tail => (i + 1) :: tail))

/-- Move the initial accumulator outside the original length fold. -/
theorem sum_acc (xs : List Nat) (a : Nat) :
    xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + x), ih (0 + x)]
    omega

/-- Expose the head contribution to the original length definition. -/
theorem sum_cons (x : Nat) (xs : List Nat) :
    sum_lengths (x :: xs) = x + sum_lengths xs := by
  simpa [sum_lengths] using sum_acc xs x

/-- Every positive strategy of the requested sum appears when fuel fits its length. -/
theorem compositions_complete (xs : List Nat) (fuel n : Nat)
    (positive : ∀ x ∈ xs, 0 < x) (total : sum_lengths xs = n)
    (size : xs.length ≤ fuel) : xs ∈ compositions fuel n := by
  induction xs generalizing fuel n with
  | nil =>
    have hn : n = 0 := by simpa [sum_lengths] using total.symm
    subst n
    cases fuel <;> simp [compositions, sum_lengths]
  | cons x xs ih =>
    have hx : 0 < x := positive x (by simp)
    have hp : ∀ y ∈ xs, 0 < y := fun y hy => positive y (by simp [hy])
    rw [sum_cons] at total
    cases fuel with
    | zero => simp at size
    | succ fuel =>
      simp only [compositions]
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨x - 1, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨xs, ?_, ?_⟩
      · apply ih fuel (n - (x - 1 + 1)) hp
        · omega
        · simp only [List.length_cons] at size
          omega
      · congr 1
        omega

/-- Positive cuts have length at most their sum. -/
theorem length_le_sum (xs : List Nat) (h : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ sum_lengths xs := by
  induction xs with
  | nil => simp [sum_lengths]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [sum_cons]
    simp only [List.length_cons]
    omega

/-- Validity of a particular strategy is a finite list decision. -/
instance validDecidable (xs : List Nat) (n : Nat) (prices : List Nat) :
    Decidable (is_valid_strategy xs n prices) :=
  inferInstanceAs (Decidable ((∀ x ∈ xs, _ ∧ _) ∧ _))

/-- Decide upper bounds and attainment over all finite positive compositions. -/
def post (n : Nat) (prices : List Nat) (result : Nat) : Prop :=
  (∀ xs ∈ compositions n n, is_valid_strategy xs n prices →
    calculate_revenue xs prices ≤ result) ∧
  (∃ xs ∈ compositions n n, is_valid_strategy xs n prices ∧
    calculate_revenue xs prices = result)

/-- Compute both bounded postcondition quantifiers. -/
instance postDecidable (n : Nat) (prices : List Nat) (result : Nat) :
    Decidable (post n prices result) := by
  unfold post
  infer_instance

/-- The finite index precondition preserves every original input predicate. -/
theorem pre_equiv (n : Nat) (prices : List Nat) :
    pre n prices ↔ rod_cutting_precond n prices := by
  constructor
  · rintro ⟨size, bound, values⟩
    exact ⟨size, bound, fun i hi => values ⟨i, hi⟩⟩
  · rintro ⟨size, bound, values⟩
    exact ⟨size, bound, fun i => values i.val i.isLt⟩

/-- Both original quantifiers range exactly over the enumerated valid strategies. -/
theorem post_equiv (n : Nat) (prices : List Nat) (result : Nat)
    (h : rod_cutting_precond n prices) :
    post n prices result ↔ rod_cutting_postcond n prices result h := by
  have complete : ∀ xs, is_valid_strategy xs n prices → xs ∈ compositions n n := by
    intro xs hx
    have positive : ∀ x ∈ xs, 0 < x := fun x hm => (hx.1 x hm).1
    exact compositions_complete xs n n positive hx.2 (hx.2 ▸ length_le_sum xs positive)
  constructor
  · rintro ⟨upper, xs, hm, valid, equal⟩
    exact ⟨fun ys hy => upper ys (complete ys hy) hy, xs, valid, equal⟩
  · rintro ⟨upper, xs, valid, equal⟩
    exact ⟨fun ys _ hy => upper ys hy, xs, complete xs valid, valid, equal⟩

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (n : Nat) (prices : List Nat) (result : Nat) (cuts : List Nat) (competitor : Bool) : Prop :=
  is_valid_strategy cuts n prices ∧
    (if competitor then calculate_revenue cuts prices ≤ result else calculate_revenue cuts prices = result)

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (n : Nat) (prices : List Nat) (result : Nat) (cuts : List Nat) (competitor : Bool) : Decidable (certificate n prices result cuts competitor) := by
  unfold certificate
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (n : Nat) (prices : List Nat) (result : Nat) (cuts : List Nat) (competitor : Bool) :
    certificate n prices result cuts competitor ↔ is_valid_strategy cuts n prices ∧
      (if competitor then calculate_revenue cuts prices ≤ result else calculate_revenue cuts prices = result) := by
  rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode the unbounded natural input and candidate before deciding contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let n ← natural (← input.getObjVal? "n")
  let prices ← (← (← input.getObjVal? "prices").getArr?).toList.mapM natural
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre n prices)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post n prices result))
    | .ok supplied => do
      let cuts ← (← supplied.getArr?).toList.mapM natural
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate n prices result cuts (kind == "lemma")))
  pure (verdict id true (some checked))

end DiffTest

/-- Run the interpreted rod-cutting judge. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
