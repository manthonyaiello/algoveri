/-! Executable contracts for integer stacks, preserving bottom-to-top order. -/

namespace DiffTest

/-- Decide the nonempty input predicate after specializing elements to integers. -/
def pre (s : VerifiableStack Int) : Prop := s.data.length > 0

/-- Decide whether a concrete stack is nonempty. -/
instance preDecidable (s : VerifiableStack Int) : Decidable (pre s) :=
  inferInstanceAs (Decidable (s.data.length > 0))

/-- Decide the exact decomposition into the remaining stack and popped value. -/
def post (s : VerifiableStack Int) (result : Int × VerifiableStack Int) : Prop :=
  s.data = result.2.data ++ [result.1]

/-- Decide finite list equality with integer elements. -/
instance postDecidable (s : VerifiableStack Int) (result : Int × VerifiableStack Int) :
    Decidable (post s result) :=
  inferInstanceAs (Decidable (s.data = result.2.data ++ [result.1]))

/-- The executable precondition agrees with the unchanged generic original. -/
theorem pre_equiv (s : VerifiableStack Int) : pre s ↔ pop_precond s := by
  simp [pre, pop_precond, VerifiableStack.is_valid, VerifiableStack.view]

/-- The executable postcondition agrees with the original for every valid input. -/
theorem post_equiv (s : VerifiableStack Int) (result : Int × VerifiableStack Int)
    (h : pop_precond s) : post s result ↔ pop_postcond s result h := by
  rcases result with ⟨value, remaining⟩
  simp [post, pop_postcond, VerifiableStack.is_valid, VerifiableStack.view]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a bottom-to-top list without narrowing its integer elements. -/
def stack (j : Lean.Json) : Except String (VerifiableStack Int) := do
  let elements ← j.getArr?
  let values ← elements.toList.mapM integer
  pure ⟨values⟩

/-- Decode a candidate pair and decide the original stack-pop contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← stack (← input.getObjVal? "stack")
  let candidate ← j.getObjVal? "candidate"
  let value ← integer (← candidate.getObjVal? "value")
  let remaining ← stack (← candidate.getObjVal? "stack")
  let accepted := decide (pre initial)
  pure (verdict id accepted
    (if accepted then some (decide (post initial (value, remaining))) else none))

end DiffTest

/-- Interpret stack-pop candidates through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
