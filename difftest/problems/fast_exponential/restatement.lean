/-! Executable power contracts over the original UInt64 domain. -/

namespace DiffTest

/-- Decide whether the natural power fits the original unsigned result range. -/
def pre (b e : UInt64) : Prop := b.toNat ^ e.toNat ≤ 2 ^ 64 - 1

/-- Compute the power bound. -/
instance preDecidable (b e : UInt64) : Decidable (pre b e) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Compare the candidate with the exact natural power. -/
def post (b e result : UInt64) : Prop := result.toNat = b.toNat ^ e.toNat

/-- Compute candidate equality. -/
instance postDecidable (b e result : UInt64) : Decidable (post b e result) :=
  inferInstanceAs (Decidable (_ = _))

/-- The executable input predicate is the unchanged original predicate. -/
theorem pre_equiv (b e : UInt64) : pre b e ↔ exponentiation_precond b e := by
  rfl

/-- The executable output predicate is the unchanged original predicate. -/
theorem post_equiv (b e result : UInt64) (h : exponentiation_precond b e) :
    post b e result ↔ exponentiation_postcond b e result h := by
  rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a UInt64 without silently reducing an out-of-range natural. -/
def unsigned (j : Lean.Json) : Except String UInt64 := do
  let n ← natural j
  if n < 2 ^ 64 then pure (UInt64.ofNat n) else throw "outside UInt64"

/-- Decide the original power contracts for one candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let b ← unsigned (← input.getObjVal? "b")
  let e ← unsigned (← input.getObjVal? "e")
  let result ← unsigned (← j.getObjVal? "candidate")
  let accepted := decide (pre b e)
  pure (verdict id accepted (if accepted then some (decide (post b e result)) else none))

end DiffTest

/-- Interpret the power judge through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
