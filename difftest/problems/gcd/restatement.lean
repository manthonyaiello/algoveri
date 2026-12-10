/-! Executable decisions for the unsigned greatest-common-divisor contracts. -/

namespace DiffTest

/-- Decide the total input predicate on unsigned inputs. -/
def pre (_a _b : UInt64) : Prop := True

/-- Compute the input decision. -/
instance preDecidable (a b : UInt64) : Decidable (pre a b) :=
  inferInstanceAs (Decidable True)

/-- Compare the candidate with the mathematical greatest common divisor. -/
def post (a b result : UInt64) : Prop :=
  result.toNat = Nat.gcd a.toNat b.toNat

/-- Compute the candidate decision. -/
instance postDecidable (a b result : UInt64) : Decidable (post a b result) :=
  inferInstanceAs (Decidable (_ = _))

/-- The executable input predicate equals the original contract. -/
theorem pre_equiv (a b : UInt64) : pre a b ↔ compute_gcd_precond a b := by
  rfl

/-- The executable output predicate equals the original contract under its input proof. -/
theorem post_equiv (a b result : UInt64) (h : compute_gcd_precond a b) :
    post a b result ↔ compute_gcd_postcond a b result h := by
  rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Interpret a decimal wire value modulo the unsigned word size. -/
def word (j : Lean.Json) : Except String UInt64 := do
  let value ← integer j
  pure (UInt64.ofNat (value % 18446744073709551616).toNat)

/-- Decode and independently decide the original input and output predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let a ← word (← input.getObjVal? "a")
  let b ← word (← input.getObjVal? "b")
  let result ← word (← j.getObjVal? "candidate")
  let accepted := decide (pre a b)
  pure (verdict id accepted (if accepted then some (decide (post a b result)) else none))

end DiffTest

/-- Run the unsigned gcd judge in the Lean interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
