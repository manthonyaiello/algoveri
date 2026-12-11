/-! Executable decisions for the original natural exponentiation contracts. -/

namespace DiffTest

/-- Every natural base and exponent satisfies the input predicate. -/
def pre (_b _e : Nat) : Prop := True

/-- Decide the total input predicate. -/
instance preDecidable (b e : Nat) : Decidable (pre b e) :=
  inferInstanceAs (Decidable True)

/-- A candidate is the mathematical natural power. -/
def post (b e result : Nat) : Prop := result = b ^ e

/-- Decide equality with the concrete natural power. -/
instance postDecidable (b e result : Nat) : Decidable (post b e result) :=
  inferInstanceAs (Decidable (result = b ^ e))

/-- The executable input predicate equals the original predicate. -/
theorem pre_equiv (b e : Nat) : pre b e ↔ exponentiation_precond b e := by
  rfl

/-- The executable output predicate equals the original for every valid input. -/
theorem post_equiv (b e result : Nat) (h : exponentiation_precond b e) :
    post b e result ↔ exponentiation_postcond b e result h := by
  rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a candidate and decide the original input and output predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let b ← natural (← input.getObjVal? "b")
  let e ← natural (← input.getObjVal? "e")
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre b e)
  pure (verdict id accepted (if accepted then some (decide (post b e result)) else none))

end DiffTest

/-- Interpret natural exponentiation cases through the shared protocol. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
