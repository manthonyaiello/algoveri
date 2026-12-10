/-! Finite decisions of the original insertion-sort contracts. -/

namespace DiffTest

/-- Every finite integer list satisfies the input predicate. -/
def pre (_v : List Int) : Prop := True

/-- Decide the total input predicate. -/
instance preDecidable (v : List Int) : Decidable (pre v) :=
  inferInstanceAs (Decidable True)

/-- Check pairwise ordering and permutation, retaining duplicate multiplicities. -/
def post (v result : List Int) : Prop :=
  result.Pairwise (· ≤ ·) ∧ result.Perm v

/-- Decide ordering and permutation on the two finite lists. -/
instance postDecidable (v result : List Int) : Decidable (post v result) :=
  inferInstanceAs (Decidable (result.Pairwise (· ≤ ·) ∧ result.Perm v))

/-- The total precondition agrees with the unchanged original. -/
theorem pre_equiv (v : List Int) : pre v ↔ insertionSort_precond v := Iff.rfl

/-- The finite postcondition agrees with the original under its precondition. -/
theorem post_equiv (v result : List Int) (h : insertionSort_precond v) :
    post v result ↔ insertionSort_postcond v result h := Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one candidate list and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let v ← (← (← input.getObjVal? "seq").getArr?).mapM integer
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM integer
  let accepted := decide (pre v.toList)
  pure (verdict id accepted
    (if accepted then some (decide (post v.toList result.toList)) else none))

end DiffTest

/-- Interpret the list-sorting judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
