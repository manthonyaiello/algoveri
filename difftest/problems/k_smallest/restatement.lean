/-! Finite permutation decisions for the original selection contracts. -/

namespace DiffTest

/-- Decide whether the zero-based selection index belongs to the input. -/
def pre (v : Array Int) (k : Nat) : Prop := k < v.size

/-- Compute the input predicate. -/
instance preDecidable (v : Array Int) (k : Nat) : Decidable (pre v k) :=
  inferInstanceAs (Decidable (k < v.size))

/-- Search all input permutations for a sorted witness attaining the candidate. -/
def post (v : Array Int) (k : Nat) (result : Int) : Prop :=
  ∃ sorted ∈ v.toList.permutations,
    sorted.length = v.size ∧ sorted.Pairwise (· ≤ ·) ∧ sorted.getD k 0 = result

/-- Compute the finite existential and its witness conditions. -/
instance postDecidable (v : Array Int) (k : Nat) (result : Int) :
    Decidable (post v k result) :=
  inferInstanceAs (Decidable (∃ sorted ∈ v.toList.permutations,
    sorted.length = v.size ∧ sorted.Pairwise (· ≤ ·) ∧ sorted.getD k 0 = result))

/-- The finite input predicate is the original precondition. -/
theorem pre_equiv (v : Array Int) (k : Nat) :
    pre v k ↔ quick_select_precond v k := Iff.rfl

/-- Instantiate the original existential body with a supplied sorted-list candidate. -/
def certificate (v : Array Int) (k : Nat) (result : Int) (s : List Int) : Prop :=
  s.length = v.size ∧ s.Pairwise (· ≤ ·) ∧ s.getD k 0 = result ∧ s.Perm v.toList

/-- Decide all conjuncts of a supplied finite certificate. -/
instance certificateDecidable (v : Array Int) (k : Nat) (result : Int) (s : List Int) :
    Decidable (certificate v k result s) := by
  unfold certificate
  infer_instance

/-- The certificate mode decides the unchanged original existential's body. -/
theorem certificate_equiv (v : Array Int) (k : Nat) (result : Int) (s : List Int) :
    certificate v k result s ↔
      s.length = v.size ∧ List.Sorted (· ≤ ·) s ∧ s.getD k 0 = result ∧ s.Perm v.toList :=
  Iff.rfl

/-- Membership in the permutation enumeration exactly bounds the original existential. -/
theorem post_equiv (v : Array Int) (k : Nat) (result : Int)
    (h : quick_select_precond v k) :
    post v k result ↔ quick_select_postcond v k result h := by
  constructor
  · rintro ⟨sorted, member, length, ordered, selected⟩
    exact ⟨sorted, (certificate_equiv v k result sorted).mp
      ⟨length, ordered, selected, List.mem_permutations.mp member⟩⟩
  · rintro ⟨sorted, body⟩
    obtain ⟨length, ordered, selected, perm⟩ := (certificate_equiv v k result sorted).mpr body
    exact ⟨sorted, List.mem_permutations.mpr perm, length, ordered, selected⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode and decide one input and selected-value candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let v ← (← (← input.getObjVal? "v").getArr?).mapM integer
  let k ← natural (← input.getObjVal? "k")
  let result ← integer (← j.getObjVal? "candidate")
  let accepted := decide (pre v k)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post v k result))
    | .ok supplied => do
      let s ← (← (← supplied.getObjVal? "sorted").getArr?).toList.mapM integer
      pure (decide (certificate v k result s))
  pure (verdict id true (some checked))

end DiffTest

/-- Run the selection judge in Lean's interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
