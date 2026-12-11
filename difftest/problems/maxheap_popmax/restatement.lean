/-! Finite decisions for removal of a maximum with multiplicities preserved. -/

namespace DiffTest
open BinaryMaxHeap

/-- Check each stored child's relation to its parent. -/
def ordered (h : BinaryMaxHeap) : Prop :=
  ∀ i : Fin h.len, 0 < i.val → h.get i.val ≤ h.get (parent i.val)

/-- Decide the bounded heap ordering predicate. -/
instance orderedDecidable (h : BinaryMaxHeap) : Decidable (ordered h) :=
  inferInstanceAs (Decidable (∀ i : Fin h.len,
    0 < i.val → h.get i.val ≤ h.get (parent i.val)))

/-- Bounded indices enumerate exactly the original heap comparisons. -/
theorem ordered_equiv (h : BinaryMaxHeap) : ordered h ↔ is_heap h := by
  constructor
  · intro ho i hi
    exact ho ⟨i, hi.2⟩ hi.1
  · intro ho i hi
    exact ho i.val ⟨hi, i.isLt⟩

/-- Require a nonempty ordered input. -/
def pre (h : BinaryMaxHeap) : Prop := ordered h ∧ h.len > 0

/-- Decide nonempty heap validity. -/
instance preDecidable (h : BinaryMaxHeap) : Decidable (pre h) :=
  inferInstanceAs (Decidable (ordered h ∧ h.len > 0))

/-- Check output ordering, length, maximality and exact multiset subtraction. -/
def post (h : BinaryMaxHeap) (result : BinaryMaxHeap × Int) : Prop :=
  ordered result.1 ∧ result.1.len = h.len - 1 ∧
  (∀ x ∈ h.storage, result.2 ≥ x) ∧ result.1.view = h.view - {result.2}

/-- Decide every finite output clause. -/
instance postDecidable (h : BinaryMaxHeap) (r : BinaryMaxHeap × Int) :
    Decidable (post h r) :=
  inferInstanceAs (Decidable (ordered r.1 ∧ r.1.len = h.len - 1 ∧
    (∀ x ∈ h.storage, r.2 ≥ x) ∧ r.1.view = h.view - {r.2}))

/-- The input decision agrees with the unchanged original. -/
theorem pre_equiv (h : BinaryMaxHeap) : pre h ↔ pop_max_precond h := by
  simp only [pre, pop_max_precond, ordered_equiv]

/-- List membership and multiset membership give the same maximum test. -/
theorem post_equiv (h : BinaryMaxHeap) (r : BinaryMaxHeap × Int)
    (hp : pop_max_precond h) : post h r ↔ pop_max_postcond h r hp := by
  rcases r with ⟨r, m⟩
  simp [post, pop_max_postcond, ordered_equiv, view]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a heap's storage while preserving order and repeated values. -/
def heap (j : Lean.Json) : Except String BinaryMaxHeap := do
  let xs ← j.getArr?
  let values ← xs.toList.mapM integer
  pure ⟨values⟩

/-- Decode and decide one candidate removal. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let h ← heap (← (← j.getObjVal? "input").getObjVal? "storage")
  let candidate ← j.getObjVal? "candidate"
  let r ← heap (← candidate.getObjVal? "storage")
  let m ← integer (← candidate.getObjVal? "max")
  let accepted := decide (pre h)
  pure (verdict id accepted (if accepted then some (decide (post h (r, m))) else none))

end DiffTest

/-- Interpret framed cases with the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
