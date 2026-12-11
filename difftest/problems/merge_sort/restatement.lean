/-! Finite decisions of the original list sorting contracts. -/

namespace DiffTest

/-- Every integer list satisfies the input predicate. -/
def pre (_v : List Int) : Prop := True

/-- Decide the total input predicate. -/
instance preDecidable (v : List Int) : Decidable (pre v) :=
  inferInstanceAs (Decidable True)

/-- Decide pairwise nondecreasing order and multiplicity-preserving permutation. -/
def post (v result : List Int) : Prop :=
  result.Pairwise (· ≤ ·) ∧ result.Perm v

/-- Compute the finite output predicate. -/
instance postDecidable (v result : List Int) : Decidable (post v result) :=
  inferInstanceAs (Decidable (result.Pairwise (· ≤ ·) ∧ result.Perm v))

/-- The finite input predicate is equivalent to the unchanged original. -/
theorem pre_equiv (v : List Int) : pre v ↔ mergeSort_precond v := Iff.rfl

/-- The finite output predicate unfolds the recorded sortedness compatibility definition. -/
theorem post_equiv (v result : List Int) (h : mergeSort_precond v) :
    post v result ↔ mergeSort_postcond v result h := Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an integer list candidate and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let v ← (← (← input.getObjVal? "v").getArr?).mapM integer
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM integer
  let accepted := decide (pre v.toList)
  pure (verdict id accepted
    (if accepted then some (decide (post v.toList result.toList)) else none))

end DiffTest

/-- Interpret list sorting candidates with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
