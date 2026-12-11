/-! Finite decisions for the original polynomial multiplication contracts. -/

namespace DiffTest

/-- Decide nonempty, length-bounded inputs with bounded coefficients. -/
def pre (a b : List Int) : Prop :=
  a.length > 0 ∧ b.length > 0 ∧ a.length + b.length ≤ 1000 ∧
    (∀ c ∈ a, -1000000 ≤ c ∧ c ≤ 1000000) ∧
    (∀ c ∈ b, -1000000 ≤ c ∧ c ≤ 1000000)

/-- Compute the input predicate through finite list membership. -/
instance preDecidable (a b : List Int) : Decidable (pre a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (∀ c ∈ a, _) ∧ (∀ c ∈ b, _)))

/-- Check every output coefficient against the original convolution fold. -/
def post (a b result : List Int) : Prop :=
  result.length = a.length + b.length - 1 ∧
    ∀ k : Fin result.length,
      result.getD k.val 0 = (List.range (k.val + 1)).foldl (fun acc i =>
        if i < a.length ∧ k.val - i < b.length then
          acc + a.getD i 0 * b.getD (k.val - i) 0
        else acc) 0

/-- Compute the finite candidate predicate. -/
instance postDecidable (a b result : List Int) : Decidable (post a b result) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin result.length, _))

/-- Finite membership preserves the complete original precondition. -/
theorem pre_equiv (a b : List Int) : pre a b ↔ poly_multiply_precond a b := by
  rfl

/-- Finite output indices preserve the complete original postcondition. -/
theorem post_equiv (a b result : List Int) (h : poly_multiply_precond a b) :
    post a b result ↔ poly_multiply_postcond a b result h := by
  constructor
  · rintro ⟨size, coefficients⟩
    exact ⟨size, fun k hk => coefficients ⟨k, hk⟩⟩
  · rintro ⟨size, coefficients⟩
    exact ⟨size, fun k => coefficients k.val k.isLt⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a polynomial pair and candidate before deciding both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let a ← (← (← input.getObjVal? "a").getArr?).toList.mapM integer
  let b ← (← (← input.getObjVal? "b").getArr?).toList.mapM integer
  let result ← (← (← j.getObjVal? "candidate").getArr?).toList.mapM integer
  let accepted := decide (pre a b)
  pure (verdict id accepted (if accepted then some (decide (post a b result)) else none))

end DiffTest

/-- Run the interpreted polynomial contract judge. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
