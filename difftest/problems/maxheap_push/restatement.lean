/-! Finite decisions for the original max-heap insertion contracts. -/

namespace DiffTest

/-- Check the parent inequality at each finite heap position. -/
def heap (h : BinaryMaxHeap) : Prop :=
  ∀ i : Fin h.len, 0 < i.val → h.get i.val ≤ h.get (BinaryMaxHeap.parent i.val)

/-- Decide the finite heap inequalities. -/
instance heapDecidable (h : BinaryMaxHeap) : Decidable (heap h) :=
  inferInstanceAs (Decidable (∀ _ : Fin h.len, _))

/-- Preserve the heap predicate over exactly its bounded indices. -/
theorem heap_equiv (h : BinaryMaxHeap) : heap h ↔ h.is_heap := by
  constructor
  · intro hh i hi
    exact hh ⟨i, hi.2⟩ hi.1
  · intro hh i hi
    exact hh i.val ⟨hi, i.isLt⟩

/-- Decide the heap property and the original capacity bound. -/
def pre (h : BinaryMaxHeap) (_v : Int) : Prop := heap h ∧ h.len < 1023

/-- Compute the finite precondition. -/
instance preDecidable (h : BinaryMaxHeap) (v : Int) : Decidable (pre h v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Preserve heap ordering, length and multiset insertion with multiplicity. -/
def post (h : BinaryMaxHeap) (v : Int) (result : BinaryMaxHeap) : Prop :=
  heap result ∧ result.len = h.len + 1 ∧ result.view = h.view + {v}

/-- Compute the finite postcondition and multiset equality. -/
instance postDecidable (h : BinaryMaxHeap) (v : Int) (result : BinaryMaxHeap) :
    Decidable (post h v result) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The executable precondition is equivalent to the original proposition. -/
theorem pre_equiv (h : BinaryMaxHeap) (v : Int) :
    pre h v ↔ BinaryMaxHeap.push_precond h v := by
  exact and_congr (heap_equiv h) Iff.rfl

/-- The executable postcondition is equivalent for every valid input. -/
theorem post_equiv (h : BinaryMaxHeap) (v : Int) (result : BinaryMaxHeap)
    (hp : BinaryMaxHeap.push_precond h v) :
    post h v result ↔ BinaryMaxHeap.push_postcond h v result hp := by
  exact and_congr (heap_equiv result) Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a list without restricting the Lean integer range. -/
def decodeHeap (j : Lean.Json) : Except String BinaryMaxHeap := do
  let values ← (← j.getArr?).mapM integer
  pure ⟨values.toList⟩

/-- Decide the unchanged input and candidate-output contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let h ← decodeHeap (← input.getObjVal? "heap")
  let v ← integer (← input.getObjVal? "v")
  let result ← decodeHeap (← j.getObjVal? "candidate")
  let accepted := decide (pre h v)
  pure (verdict id accepted (if accepted then some (decide (post h v result)) else none))

end DiffTest

/-- Run the heap judge through the shared interpreted protocol. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
