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

end DiffTest
