/-! Executable decisions for the original longest-common-subsequence contracts. -/

namespace DiffTest

/-- Decide the two original sequence-length bounds. -/
def pre (s t : List Char) : Prop := s.length ≤ 3000 ∧ t.length ≤ 3000

/-- Compute the original input predicate on concrete lists. -/
instance preDecidable (s t : List Char) : Decidable (pre s t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Compare a candidate with the original terminating length recursion. -/
def post (s t : List Char) (result : Nat) : Prop := result = lcs_spec s t

/-- Compute the candidate predicate on concrete lists. -/
instance postDecidable (s t : List Char) (result : Nat) : Decidable (post s t result) :=
  inferInstanceAs (Decidable (_ = _))

/-- The executable input predicate is definitionally the original predicate. -/
theorem pre_equiv (s t : List Char) :
    pre s t ↔ solve_longest_common_subsequence_precond s t := Iff.rfl

/-- The executable output predicate preserves every original candidate decision. -/
theorem post_equiv (s t : List Char) (result : Nat)
    (h : solve_longest_common_subsequence_precond s t) :
    post s t result ↔ solve_longest_common_subsequence_postcond s t result h := Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a Unicode scalar without silently replacing an invalid code point. -/
def scalar (j : Lean.Json) : Except String Char := do
  let n ← natural j
  if n > 0x10FFFF ∨ (0xD800 ≤ n ∧ n ≤ 0xDFFF) then
    throw "invalid Unicode scalar"
  pure (Char.ofNat n)

/-- Decode a case and decide its precondition before evaluating its postcondition. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let s ← (← (← input.getObjVal? "s").getArr?).mapM scalar
  let t ← (← (← input.getObjVal? "t").getArr?).mapM scalar
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre s.toList t.toList)
  pure (verdict id accepted
    (if accepted then some (decide (post s.toList t.toList result)) else none))

end DiffTest

/-- Run the contract judge using Lean's interpreter and shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
