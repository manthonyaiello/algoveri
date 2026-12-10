/-! Finite interval decisions for the unchanged maximum-subarray contracts. -/

namespace DiffTest

/-- Decide the original nonempty and maximum-length requirements. -/
def pre (seq : List Int) : Prop :=
  0 < seq.length ∧ seq.length ≤ 100000

/-- Compute the finite input predicate. -/
instance preDecidable (seq : List Int) : Decidable (pre seq) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Enumerate every interval, including empty intervals, for both output clauses. -/
def post (seq : List Int) (result : Int) : Prop :=
  (∀ i j : Fin (seq.length + 1), i.val ≤ j.val → spec_sum seq i.val j.val ≤ result) ∧
  (∃ i j : Fin (seq.length + 1), i.val ≤ j.val ∧ spec_sum seq i.val j.val = result)

/-- Refute negative candidates by the empty interval, then decide finite endpoints. -/
instance postDecidable (seq : List Int) (result : Int) : Decidable (post seq result) :=
  if negative : result < 0 then
    isFalse (by
      intro h
      have bound := h.1 ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Nat.le_refl 0)
      have nonnegative : (0 : Int) ≤ result := by simpa [spec_sum] using bound
      exact (not_le_of_gt negative) nonnegative)
  else
    inferInstanceAs (Decidable (
      (∀ i j : Fin (seq.length + 1), i.val ≤ j.val → spec_sum seq i.val j.val ≤ result) ∧
      (∃ i j : Fin (seq.length + 1), i.val ≤ j.val ∧ spec_sum seq i.val j.val = result)))

/-- The finite precondition is the original precondition. -/
theorem pre_equiv (seq : List Int) : pre seq ↔ maxSubarraySum_precond seq := by
  rfl

/-- Bounded endpoints capture exactly the original natural-number quantifiers. -/
theorem post_equiv (seq : List Int) (result : Int) (h : maxSubarraySum_precond seq) :
    post seq result ↔ maxSubarraySum_postcond seq result h := by
  constructor
  · rintro ⟨upper, attained⟩
    constructor
    · intro i j hij hj
      exact upper ⟨i, Nat.lt_succ_of_le (Nat.le_trans hij hj)⟩
        ⟨j, Nat.lt_succ_of_le hj⟩ hij
    · obtain ⟨i, j, hij, heq⟩ := attained
      exact ⟨i.val, j.val, hij, Nat.le_of_lt_succ j.isLt, heq⟩
  · rintro ⟨upper, attained⟩
    constructor
    · intro i j hij
      exact upper i.val j.val hij (Nat.le_of_lt_succ j.isLt)
    · obtain ⟨i, j, hij, hj, heq⟩ := attained
      exact ⟨⟨i, Nat.lt_succ_of_le (Nat.le_trans hij hj)⟩,
        ⟨j, Nat.lt_succ_of_le hj⟩, hij, heq⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an unbounded integer candidate and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let seq ← (← (← input.getObjVal? "seq").getArr?).mapM integer
  let result ← integer (← j.getObjVal? "candidate")
  let accepted := decide (pre seq.toList)
  pure (verdict id accepted (if accepted then some (decide (post seq.toList result)) else none))

end DiffTest

/-- Interpret the maximum-subarray judge through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
