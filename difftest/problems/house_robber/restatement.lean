/-! Finite robbery plans and decisions of the unchanged contracts. -/

namespace DiffTest

/-- Decide the input bounds using finite list positions. -/
def pre (nums : List Nat) : Prop :=
  nums.length ≤ 100 ∧ ∀ i : Fin nums.length, nums.getD i 0 ≤ 10000

/-- Compute the finite input predicate. -/
instance preDecidable (nums : List Nat) : Decidable (pre nums) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin nums.length, _))

/-- Decide range and consecutive-gap constraints over finite positions. -/
def valid (houses : List Nat) (len : Nat) : Prop :=
  (∀ i : Fin houses.length, houses.getD i 0 < len) ∧
  (∀ i : Fin (houses.length - 1), houses.getD (i.val + 1) 0 ≥ houses.getD i 0 + 2)

/-- Compute plan validity over finite positions. -/
instance validDecidable (houses : List Nat) (len : Nat) : Decidable (valid houses len) :=
  inferInstanceAs (Decidable ((∀ _ : Fin houses.length, _) ∧
    (∀ _ : Fin (houses.length - 1), _)))

/-- Finite position checks preserve the original validity predicate. -/
theorem valid_equiv (houses : List Nat) (len : Nat) :
    valid houses len ↔ is_valid_robbery houses len := by
  constructor
  · rintro ⟨bounds, gaps⟩
    exact ⟨fun i hi => bounds ⟨i, hi⟩, fun i hi => gaps ⟨i, hi⟩⟩
  · rintro ⟨bounds, gaps⟩
    exact ⟨fun i => bounds i.val i.isLt, fun i => gaps i.val i.isLt⟩

/-- Every valid plan is an increasing sublist of the finite index range. -/
theorem valid_sublist (houses : List Nat) (len : Nat)
    (h : is_valid_robbery houses len) : houses.Sublist (List.range len) := by
  have increasing : ∀ j i, i < j → j < houses.length →
      houses.getD i 0 < houses.getD j 0 := by
    intro j
    induction j with
    | zero => intros; omega
    | succ j ih =>
      intro i hij hj
      have gap := h.2 j (by omega)
      by_cases heq : i = j
      · subst i; omega
      · have earlier := ih i (by omega) (by omega)
        omega
  have sorted : houses.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa [List.getD, hi, hj] using increasing j i hij hj
  apply List.sublist_of_subperm_of_pairwise (r := (· < ·))
    (List.subperm_of_subset sorted.nodup ?_) sorted List.pairwise_lt_range
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact List.mem_range.mpr (by simpa [List.getD, hi] using h.1 i hi)

/-- Enumerate every valid robbery plan by filtering sublists of the index range. -/
def plans (len : Nat) : List (List Nat) :=
  (List.range len).sublists.filter (fun houses => decide (valid houses len))

/-- Membership in the finite enumeration is exactly original plan validity. -/
theorem mem_plans (houses : List Nat) (len : Nat) :
    houses ∈ plans len ↔ is_valid_robbery houses len := by
  simp only [plans, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => (valid_equiv houses len).mp h.2
  · intro h
    exact ⟨List.mem_sublists.mpr (valid_sublist houses len h),
      (valid_equiv houses len).mpr h⟩

/-- Decide upper-bound and attainability clauses over all valid plans. -/
def post (nums : List Nat) (result : Nat) : Prop :=
  (∀ houses ∈ plans nums.length, total_loot houses nums ≤ result) ∧
  (∃ houses ∈ plans nums.length, total_loot houses nums = result)

/-- Compute the finite postcondition. -/
instance postDecidable (nums : List Nat) (result : Nat) : Decidable (post nums result) :=
  inferInstanceAs (Decidable ((∀ _ ∈ plans nums.length, _) ∧ (∃ _ ∈ plans nums.length, _)))

/-- Finite input decisions preserve the original precondition. -/
theorem pre_equiv (nums : List Nat) : pre nums ↔ rob_precond nums := by
  constructor
  · rintro ⟨bound, values⟩
    exact ⟨bound, fun i hi => values ⟨i, hi⟩⟩
  · rintro ⟨bound, values⟩
    exact ⟨bound, fun i => values i.val i.isLt⟩

/-- Finite plans preserve both original postcondition clauses for every candidate. -/
theorem post_equiv (nums : List Nat) (result : Nat) (h : rob_precond nums) :
    post nums result ↔ rob_postcond nums result h := by
  simp only [post, rob_postcond, seq_u64_to_int, mem_plans]

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (nums : List Nat) (result : Nat) (houses : List Nat) (competitor : Bool) : Prop :=
  valid houses nums.length ∧ (if competitor then total_loot houses nums ≤ result
    else total_loot houses nums = result)

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (nums : List Nat) (result : Nat) (houses : List Nat) (competitor : Bool) : Decidable (certificate nums result houses competitor) := by
  unfold certificate
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (nums : List Nat) (result : Nat) (houses : List Nat) (competitor : Bool) :
    certificate nums result houses competitor ↔ is_valid_robbery houses nums.length ∧ (if competitor then total_loot houses nums ≤ result
      else total_loot houses nums = result) := by
  exact and_congr (valid_equiv houses nums.length) Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one input and candidate, then decide the two finite contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let nums ← (← (← input.getObjVal? "nums").getArr?).toList.mapM natural
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre nums)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post nums result))
    | .ok supplied => do
      let houses ← (← supplied.getArr?).toList.mapM natural
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate nums result houses (kind == "lemma")))
  pure (verdict id true (some checked))

end DiffTest

/-- Run the robbery contract judge in Lean's interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
