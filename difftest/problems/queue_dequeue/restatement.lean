/-! Executable contracts for a queue over decidable elements. -/

namespace DiffTest

/-- Decide nonemptiness of the queue's finite view. -/
def pre {T : Type} (q : VerifiableQueue T) : Prop := 0 < q.data.length

/-- Decide the finite input predicate. -/
instance preDecidable {T : Type} (q : VerifiableQueue T) : Decidable (pre q) :=
  inferInstanceAs (Decidable (0 < q.data.length))

/-- Compare the input with the returned head followed by the candidate tail. -/
def post {T : Type} (q : VerifiableQueue T) (result : T × VerifiableQueue T) : Prop :=
  q.data = result.1 :: result.2.data

/-- Decide finite sequence equality for decidable elements. -/
instance postDecidable {T : Type} [DecidableEq T] (q : VerifiableQueue T)
    (result : T × VerifiableQueue T) : Decidable (post q result) :=
  inferInstanceAs (Decidable (q.data = result.1 :: result.2.data))

/-- Nonemptiness is equivalent to the original valid-input contract. -/
theorem pre_equiv {T : Type} (q : VerifiableQueue T) : pre q ↔ dequeue_precond q := by
  simp [pre, dequeue_precond, VerifiableQueue.is_valid, VerifiableQueue.view]

/-- Finite equality is equivalent to the unchanged original output contract. -/
theorem post_equiv {T : Type} (q : VerifiableQueue T) (result : T × VerifiableQueue T)
    (h : dequeue_precond q) : post q result ↔ dequeue_postcond q result h := by
  rcases result with ⟨value, tail⟩
  simp [post, dequeue_postcond, VerifiableQueue.is_valid, VerifiableQueue.view]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a queue of unbounded integers from decimal JSON strings. -/
def queue (j : Lean.Json) : Except String (VerifiableQueue Int) := do
  let values ← j.getArr?
  pure ⟨(← values.toList.mapM integer)⟩

/-- Decode a returned element and queue and judge both contracts independently. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let q ← queue (← input.getObjVal? "queue")
  let candidate ← j.getObjVal? "candidate"
  let value ← integer (← candidate.getObjVal? "value")
  let tail ← queue (← candidate.getObjVal? "queue")
  let accepted := decide (pre q)
  pure (verdict id accepted (if accepted then some (decide (post q (value, tail))) else none))

end DiffTest

/-- Interpret queue candidates with a separate exception boundary for every case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
