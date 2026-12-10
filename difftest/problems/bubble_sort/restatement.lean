/-! Executable decisions for the unchanged list-sorting contracts. -/

namespace DiffTest

/-- Every integer list satisfies the input predicate. -/
def pre (_v : List Int) : Prop := True

/-- Decide the total input predicate. -/
instance preDecidable (v : List Int) : Decidable (pre v) := isTrue trivial

/-- Check pairwise nondecreasing order and exact list permutation. -/
def post (v result : List Int) : Prop :=
  result.Pairwise (· ≤ ·) ∧ result.Perm v

/-- Decide both finite list predicates. -/
instance postDecidable (v result : List Int) : Decidable (post v result) :=
  inferInstanceAs (Decidable (result.Pairwise (· ≤ ·) ∧ result.Perm v))

/-- The executable input predicate unfolds to the original. -/
theorem pre_equiv (v : List Int) : pre v ↔ bubble_sort_precond v := Iff.rfl

/-- The executable output predicate unfolds to the original through Sorted. -/
theorem post_equiv (v result : List Int) (h : bubble_sort_precond v) :
    post v result ↔ bubble_sort_postcond v result h := Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a list candidate and decide both contract predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let v ← (← (← input.getObjVal? "v").getArr?).mapM integer
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM integer
  let accepted := decide (pre v.toList)
  pure (verdict id accepted
    (if accepted then some (decide (post v.toList result.toList)) else none))

end DiffTest

/-- Run the sorting judge in Lean's interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
