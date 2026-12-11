/-! Executable contracts for optimized trial division. -/

namespace DiffTest

/-- Accept every natural-number input. -/
def pre (_n : Nat) : Prop := True

/-- Decide the total input predicate. -/
instance preDecidable (n : Nat) : Decidable (pre n) := inferInstanceAs (Decidable True)

/-- Test small divisors before enumerating the bounded divisor range. -/
def prime (n : Nat) : Prop :=
  1 < n ∧ (2 < n → n % 2 ≠ 0) ∧ (3 < n → n % 3 ≠ 0) ∧
    ∀ d : Fin n, 1 < d.val → n % d.val ≠ 0

/-- Decide primality using finite divisor checks. -/
instance primeDecidable (n : Nat) : Decidable (prime n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ∀ _ : Fin n, _))

/-- The guarded finite checks equal the original natural-number divisor predicate. -/
theorem prime_equiv (n : Nat) :
    prime n ↔ (n > 1 ∧ ∀ d : Nat, 1 < d ∧ d < n → n % d ≠ 0) := by
  constructor
  · rintro ⟨hn, _, _, all⟩
    exact ⟨hn, fun d hd => all ⟨d, hd.2⟩ hd.1⟩
  · rintro ⟨hn, all⟩
    exact ⟨hn, fun h => all 2 ⟨by omega, h⟩,
      fun h => all 3 ⟨by omega, h⟩, fun d hd => all d.val ⟨hd, d.isLt⟩⟩

/-- Compare the candidate Boolean with the finite primality predicate. -/
def post (n : Nat) (result : Bool) : Prop := result = true ↔ prime n

/-- Decide the candidate output contract. -/
instance postDecidable (n : Nat) (result : Bool) : Decidable (post n result) :=
  inferInstanceAs (Decidable (_ ↔ prime n))

/-- The executable input predicate equals the original precondition. -/
theorem pre_equiv (n : Nat) : pre n ↔ check_prime_precond n := Iff.rfl

/-- The finite output predicate equals the unchanged original contract. -/
theorem post_equiv (n : Nat) (result : Bool) (h : check_prime_precond n) :
    post n result ↔ check_prime_postcond n result h := by
  unfold post check_prime_postcond
  rw [prime_equiv]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one natural input and Boolean candidate and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let n ← natural (← input.getObjVal? "n")
  let result ← (← j.getObjVal? "candidate").getBool?
  let accepted := decide (pre n)
  pure (verdict id accepted (if accepted then some (decide (post n result)) else none))

end DiffTest

/-- Run the primality contract judge through the shared interpreter protocol. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
