/-! Constructive decisions of the unchanged abstract ring-buffer contracts. -/

namespace DiffTest

/-- Decide validity and nonemptiness of an abstract ring buffer. -/
def pre {T : Type} (rb : RingBuffer T) : Prop :=
  (rb.capacity > 0 ∧ rb.view.length ≤ rb.capacity) ∧ rb.view.length > 0

/-- Decide the arithmetic input predicate without inspecting stored elements. -/
instance preDecidable {T : Type} (rb : RingBuffer T) : Decidable (pre rb) :=
  inferInstanceAs (Decidable
    ((rb.capacity > 0 ∧ rb.view.length ≤ rb.capacity) ∧ rb.view.length > 0))

/-- State output validity, capacity preservation and exact removal of the front. -/
def post {T : Type} (rb : RingBuffer T) (result : T × RingBuffer T) : Prop :=
  (result.2.capacity > 0 ∧ result.2.view.length ≤ result.2.capacity) ∧
  result.2.capacity = rb.capacity ∧ rb.view = result.1 :: result.2.view

/-- Decide the finite output predicate using constructive element equality. -/
instance postDecidable {T : Type} [DecidableEq T]
    (rb : RingBuffer T) (result : T × RingBuffer T) : Decidable (post rb result) :=
  inferInstanceAs (Decidable
    ((result.2.capacity > 0 ∧ result.2.view.length ≤ result.2.capacity) ∧
      result.2.capacity = rb.capacity ∧ rb.view = result.1 :: result.2.view))

/-- The executable precondition is definitionally the original proposition. -/
theorem pre_equiv {T : Type} (rb : RingBuffer T) : pre rb ↔ dequeue_precond rb := by
  rfl

/-- The executable postcondition is the original proposition for every candidate. -/
theorem post_equiv {T : Type} (rb : RingBuffer T) (result : T × RingBuffer T)
    (h : dequeue_precond rb) : post rb result ↔ dequeue_postcond rb result h := by
  cases result
  rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode the abstract capacity and finite logical view of one physical layout. -/
def buffer (j : Lean.Json) : Except String (RingBuffer Int) := do
  let capacity ← natural (← j.getObjVal? "capacity")
  let view ← (← (← j.getObjVal? "view").getArr?).mapM integer
  pure ⟨capacity, view.toList⟩

/-- Decide the contracts for signed integer elements and a candidate buffer. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let initial ← buffer (← j.getObjVal? "input")
  let candidate ← j.getObjVal? "candidate"
  let value ← integer (← candidate.getObjVal? "value")
  let final ← buffer candidate
  let accepted := decide (pre initial)
  pure (verdict id accepted
    (if accepted then some (decide (post initial (value, final))) else none))

end DiffTest

/-- Interpret each dequeue candidate through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
