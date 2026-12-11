/-! Finite decisions of the unchanged naive byte-search contracts. -/

namespace DiffTest

/-- Decide the original pair of strict length bounds. -/
def pre (haystack needle : Array UInt8) : Prop :=
  haystack.size < 1000000 ∧ needle.size < 1000000

/-- Compute the finite input predicate. -/
instance preDecidable (haystack needle : Array UInt8) : Decidable (pre haystack needle) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Decide a match by enumerating the needle's character offsets. -/
def matching (haystack needle : Array UInt8) (i : Nat) : Prop :=
  i + needle.size ≤ haystack.size ∧
    ∀ j : Fin needle.size, haystack.getD (i + j.val) 0 = needle.getD j.val 0

/-- Compute the bounded match predicate. -/
instance matchingDecidable (haystack needle : Array UInt8) (i : Nat) :
    Decidable (matching haystack needle i) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin needle.size, _))

/-- Finite character enumeration preserves the original match predicate. -/
theorem matching_equiv (haystack needle : Array UInt8) (i : Nat) :
    matching haystack needle i ↔ matches_at haystack needle i := by
  constructor
  · rintro ⟨bound, chars⟩
    exact ⟨bound, fun j hj => chars ⟨j, hj⟩⟩
  · rintro ⟨bound, chars⟩
    exact ⟨bound, fun j => chars j.val j.isLt⟩

/-- Decide soundness and completeness over the inclusive haystack boundaries. -/
def post (haystack needle : Array UInt8) (result : Array Nat) : Prop :=
  (∀ k : Fin result.size, matching haystack needle (result.getD k.val 0)) ∧
  (∀ i : Fin (haystack.size + 1), matching haystack needle i.val →
    ∃ k : Fin result.size, result.getD k.val 0 = i.val)

/-- Compute both finite output clauses, allowing arbitrary order and duplicates. -/
instance postDecidable (haystack needle : Array UInt8) (result : Array Nat) :
    Decidable (post haystack needle result) :=
  inferInstanceAs (Decidable ((∀ _ : Fin result.size, _) ∧
    (∀ _ : Fin (haystack.size + 1), _ → ∃ _ : Fin result.size, _)))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (haystack needle : Array UInt8) :
    pre haystack needle ↔ naive_search_precond haystack needle := Iff.rfl

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (haystack needle : Array UInt8) (result : Array Nat)
    (h : naive_search_precond haystack needle) :
    post haystack needle result ↔ naive_search_postcond haystack needle result h := by
  constructor
  · rintro ⟨sound, complete⟩
    constructor
    · intro k hk
      exact (matching_equiv haystack needle _).mp (sound ⟨k, hk⟩)
    · intro i hi
      have bound : i < haystack.size + 1 := by
        have hb := hi.1
        omega
      obtain ⟨k, hk⟩ := complete ⟨i, bound⟩ ((matching_equiv haystack needle i).mpr hi)
      exact ⟨k.val, k.isLt, hk⟩
  · rintro ⟨sound, complete⟩
    constructor
    · intro k
      exact (matching_equiv haystack needle _).mpr (sound k.val k.isLt)
    · intro i hi
      obtain ⟨k, hk, heq⟩ := complete i.val ((matching_equiv haystack needle i.val).mp hi)
      exact ⟨⟨k, hk⟩, heq⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a byte while rejecting values outside the original UInt8 domain. -/
def byte (j : Lean.Json) : Except String UInt8 := do
  let n ← natural j
  if n > 255 then throw "byte out of range" else pure n.toUInt8

/-- Decode explicit bytes or a repeated-byte array at a length boundary. -/
def bytes (j : Lean.Json) : Except String (Array UInt8) := do
  match j with
  | .arr values => values.mapM byte
  | _ =>
    let value ← byte (← j.getObjVal? "repeat")
    let size ← natural (← j.getObjVal? "size")
    pure (Array.replicate size value)

/-- Decode a candidate offset array and decide the original two contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let haystack ← bytes (← input.getObjVal? "haystack")
  let needle ← bytes (← input.getObjVal? "needle")
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM natural
  let accepted := decide (pre haystack needle)
  pure (verdict id accepted (if accepted then some (decide (post haystack needle result)) else none))

end DiffTest

/-- Interpret byte-search cases through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
