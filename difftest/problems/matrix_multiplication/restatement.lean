/-! Finite decisions for the unchanged matrix multiplication contracts. -/

namespace DiffTest

/-- Check rectangularity over the finite set of row positions. -/
def rectangular (m : List (List Nat)) : Prop :=
  ∀ i j : Fin m.length, (m.getD i []).length = (m.getD j []).length

/-- Finite rectangularity preserves the original bounded natural quantifiers. -/
theorem rectangular_equiv (m : List (List Nat)) :
    rectangular m ↔ ∀ i j, i < m.length → j < m.length →
      (m.getD i []).length = (m.getD j []).length := by
  constructor
  · intro h i j hi hj
    exact h ⟨i, hi⟩ ⟨j, hj⟩
  · intro h i j
    exact h i j i.isLt j.isLt

/-- Decide every original dimension, rectangularity and element bound. -/
def pre (a b : List (List Nat)) : Prop :=
  a.length > 0 ∧ a.length ≤ 10 ∧
  (∀ row ∈ a, row.length > 0) ∧ (∀ row ∈ a, row.length ≤ 10) ∧
  rectangular a ∧
  (∀ row ∈ a, ∀ val ∈ row, val ≤ 100) ∧
  (∀ row ∈ b, ∀ val ∈ row, val ≤ 100) ∧
  b.length > 0 ∧ b.length ≤ 10 ∧
  (∀ row ∈ b, row.length > 0) ∧ (∀ row ∈ b, row.length ≤ 10) ∧
  rectangular b ∧ (a.getD 0 []).length = b.length

/-- Execute the finite input predicate. -/
instance preDecidable (a b : List (List Nat)) : Decidable (pre a b) := by
  unfold pre rectangular
  infer_instance

/-- Check candidate dimensions and each cell using the original finite fold. -/
def post (a b result : List (List Nat)) : Prop :=
  result.length = a.length ∧
  (∀ row ∈ result, row.length = (b.getD 0 []).length) ∧
  (∀ i : Fin result.length, ∀ j : Fin (result.getD 0 []).length,
    (result.getD i []).getD j 0 = inner_product (a.getD i []) j b)

/-- Execute the finite output predicate. -/
instance postDecidable (a b result : List (List Nat)) : Decidable (post a b result) := by
  unfold post
  infer_instance

/-- Relate the finite input predicate to the unchanged original precondition. -/
theorem pre_equiv (a b : List (List Nat)) :
    pre a b ↔ matrix_multiply_precond a b := by
  simp only [pre, rectangular_equiv, matrix_multiply_precond]

/-- Relate the finite output predicate under every original precondition proof. -/
theorem post_equiv (a b result : List (List Nat)) (h : matrix_multiply_precond a b) :
    post a b result ↔ matrix_multiply_postcond a b result h := by
  constructor
  · rintro ⟨rows, widths, cells⟩
    exact ⟨rows, widths, fun i j hi hj => cells ⟨i, hi⟩ ⟨j, hj⟩⟩
  · rintro ⟨rows, widths, cells⟩
    exact ⟨rows, widths, fun i j => cells i j i.isLt j.isLt⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a matrix of unbounded decimal natural numbers. -/
def matrix (j : Lean.Json) : Except String (List (List Nat)) := do
  let rows ← j.getArr?
  let decoded ← rows.mapM fun row => do
    let cells ← row.getArr?
    pure (← cells.mapM natural).toList
  pure decoded.toList

/-- Decide the input and candidate contracts independently. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let a ← matrix (← input.getObjVal? "a")
  let b ← matrix (← input.getObjVal? "b")
  let result ← matrix (← j.getObjVal? "candidate")
  let accepted := decide (pre a b)
  pure (verdict id accepted (if accepted then some (decide (post a b result)) else none))

end DiffTest

/-- Run the matrix judge through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
