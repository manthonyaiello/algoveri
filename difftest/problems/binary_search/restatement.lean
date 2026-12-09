/-! Executable predicates equivalent to the original binary-search contracts. -/

namespace DiffTest

/-- Finite decision of the original length bound and pairwise ordering. -/
def pre (seq : Array Int) (_target : Int) : Prop :=
  seq.size ≤ 0x7FFFFFFF ∧
    ∀ i j : Fin seq.size, i.val < j.val → seq.getD i.val 0 ≤ seq.getD j.val 0

/-- Compute the finite input predicate. -/
instance preDecidable (seq : Array Int) (target : Int) : Decidable (pre seq target) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ _ : Fin seq.size, _))

/-- Preserve the original lower-bound partition over finite indices. -/
def post (seq : Array Int) (target : Int) (result : Nat) : Prop :=
  result ≤ seq.size ∧
    (∀ i : Fin result, seq.getD i.val 0 < target) ∧
    (∀ i : Fin seq.size, result ≤ i.val → seq.getD i.val 0 ≥ target)

/-- Compute the finite candidate predicate, short-circuiting an excessive result. -/
instance postDecidable (seq : Array Int) (target : Int) (result : Nat) :
    Decidable (post seq target result) :=
  inferInstanceAs (Decidable (_ ∧ (∀ _ : Fin result, _) ∧ (∀ _ : Fin seq.size, _)))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (seq : Array Int) (target : Int) :
    pre seq target ↔ binary_search_lower_bound_precond seq target := by
  constructor
  · rintro ⟨bound, sorted⟩
    refine ⟨bound, ?_⟩
    intro i j h
    exact sorted ⟨i, Nat.lt_trans h.1 h.2⟩ ⟨j, h.2⟩ h.1
  · rintro ⟨bound, sorted⟩
    refine ⟨bound, ?_⟩
    intro i j h
    exact sorted i.val j.val ⟨h, j.isLt⟩

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (seq : Array Int) (target : Int) (result : Nat)
    (h : binary_search_lower_bound_precond seq target) :
    post seq target result ↔ binary_search_lower_bound_postcond seq target result h := by
  constructor
  · rintro ⟨bound, left, right⟩
    refine ⟨bound, ?_, ?_⟩
    · intro i hi
      exact left ⟨i, hi⟩
    · intro i hi
      exact right ⟨i, hi.2⟩ hi.1
  · rintro ⟨bound, left, right⟩
    exact ⟨bound, fun i => left i.val i.isLt,
      fun i hi => right i.val ⟨hi, i.isLt⟩⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one binary-search candidate and decide its two contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let seq ← (← (← input.getObjVal? "seq").getArr?).mapM integer
  let target ← integer (← input.getObjVal? "target")
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre seq target)
  pure (verdict id accepted (if accepted then some (decide (post seq target result)) else none))

end DiffTest

/-- Run the binary-search judge in Lean's interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
