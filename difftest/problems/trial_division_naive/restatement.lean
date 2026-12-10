/-! Finite decisions of the original trial-division contracts. -/

namespace DiffTest

/-- The input predicate accepts every natural number. -/
def pre (_n : Nat) : Prop := True

/-- Decide the total input predicate. -/
instance preDecidable (n : Nat) : Decidable (pre n) := inferInstanceAs (Decidable True)

/-- Test proper divisors with early checks for two and three. -/
def prime (n : Nat) : Prop :=
  n > 1 ∧ (n ≤ 2 ∨ n % 2 ≠ 0) ∧ (n ≤ 3 ∨ n % 3 ≠ 0) ∧
    ∀ d : Fin n, 1 < d.val → n % d.val ≠ 0

/-- Decide primality over the finite divisor range. -/
instance primeDecidable (n : Nat) : Decidable (prime n) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _) ∧ (_ ∨ _) ∧ ∀ _ : Fin n, _))

/-- Compare the candidate Boolean with the finite primality predicate. -/
def post (n : Nat) (result : Bool) : Prop := result = true ↔ prime n

/-- Decide the candidate output predicate. -/
instance postDecidable (n : Nat) (result : Bool) : Decidable (post n result) :=
  inferInstanceAs (Decidable (_ ↔ prime n))

/-- The executable input predicate equals the original predicate. -/
theorem pre_equiv (n : Nat) : pre n ↔ check_prime_precond n := by
  rfl

/-- The finite divisor predicate preserves the original output contract. -/
theorem post_equiv (n : Nat) (result : Bool) (h : check_prime_precond n) :
    post n result ↔ check_prime_postcond n result h := by
  have equivalent : prime n ↔
      (n > 1 ∧ ∀ d : Nat, 1 < d ∧ d < n → n % d ≠ 0) := by
    constructor
    · rintro ⟨large, _, _, divisors⟩
      exact ⟨large, fun d hd => divisors ⟨d, hd.2⟩ hd.1⟩
    · rintro ⟨large, divisors⟩
      refine ⟨large, ?_, ?_, ?_⟩
      · by_cases bound : n ≤ 2
        · exact Or.inl bound
        · exact Or.inr (divisors 2 ⟨by omega, by omega⟩)
      · by_cases bound : n ≤ 3
        · exact Or.inl bound
        · exact Or.inr (divisors 3 ⟨by omega, by omega⟩)
      · intro d hd
        exact divisors d.val ⟨hd, d.isLt⟩
  exact iff_congr Iff.rfl equivalent

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one natural-number input and Boolean candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let n ← natural (← input.getObjVal? "n")
  let result ← (← j.getObjVal? "candidate").getBool?
  let accepted := decide (pre n)
  pure (verdict id accepted (if accepted then some (decide (post n result)) else none))

end DiffTest

/-- Run the interpreted primality contract judge. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
