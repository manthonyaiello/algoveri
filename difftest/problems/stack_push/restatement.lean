/-! Executable stack contracts for elements with decidable equality. -/

namespace DiffTest

/-- Every backing list satisfies the stack input predicate. -/
def pre {T : Type} (_s : VerifiableStack T) (_v : T) : Prop := True

/-- Decide the total stack input predicate. -/
instance preDecidable {T : Type} (s : VerifiableStack T) (v : T) :
    Decidable (pre s v) := inferInstanceAs (Decidable True)

/-- The candidate list is the input list with the new element appended. -/
def post {T : Type} (s : VerifiableStack T) (v : T)
    (result : VerifiableStack T) : Prop := result.data = s.data ++ [v]

/-- Decide stack output equality using the element equality decision. -/
instance postDecidable {T : Type} [DecidableEq T] (s : VerifiableStack T)
    (v : T) (result : VerifiableStack T) : Decidable (post s v result) :=
  inferInstanceAs (Decidable (result.data = s.data ++ [v]))

/-- The executable input predicate equals the unchanged original for every type. -/
theorem pre_equiv {T : Type} (s : VerifiableStack T) (v : T) :
    pre s v ↔ push_precond s v := Iff.rfl

/-- The executable output predicate equals the unchanged original for every type. -/
theorem post_equiv {T : Type} (s : VerifiableStack T) (v : T)
    (result : VerifiableStack T) (h : push_precond s v) :
    post s v result ↔ push_postcond s v result h := by
  simp [post, push_postcond, VerifiableStack.is_valid, VerifiableStack.view]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a stack of unbounded integer elements in bottom-to-top order. -/
def stack (j : Lean.Json) : Except String (VerifiableStack Int) := do
  let items ← j.getArr?
  let data ← items.toList.mapM integer
  pure ⟨data⟩

/-- Decide the stack contracts without invoking the original implementation. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let s ← stack (← input.getObjVal? "stack")
  let v ← integer (← input.getObjVal? "v")
  let result ← stack (← j.getObjVal? "candidate")
  let accepted := decide (pre s v)
  pure (verdict id accepted (if accepted then some (decide (post s v result)) else none))

end DiffTest

/-- Interpret stack candidates through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
