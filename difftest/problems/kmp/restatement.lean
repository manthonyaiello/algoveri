/-! Finite decisions for byte-pattern soundness and completeness. -/

namespace DiffTest

/-- Decide the two original size bounds. -/
def pre (haystack needle : Array UInt8) : Prop :=
  haystack.size < 1000000 ∧ needle.size < 1000000

/-- Compute the input predicate. -/
instance preDecidable (haystack needle : Array UInt8) : Decidable (pre haystack needle) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Check a match using only the pattern's finite offsets. -/
def matchAt (haystack needle : Array UInt8) (i : Nat) : Prop :=
  i + needle.size ≤ haystack.size ∧
    ∀ j : Fin needle.size, haystack.getD (i + j.val) 0 = needle.getD j.val 0

/-- Compute one finite match predicate. -/
instance matchDecidable (haystack needle : Array UInt8) (i : Nat) :
    Decidable (matchAt haystack needle i) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin needle.size, _))

/-- Relate finite pattern offsets to the original natural-number quantifier. -/
theorem match_equiv (haystack needle : Array UInt8) (i : Nat) :
    matchAt haystack needle i ↔ matchesAt haystack needle i := by
  constructor
  · rintro ⟨bound, elements⟩
    exact ⟨bound, fun j hj => elements ⟨j, hj⟩⟩
  · rintro ⟨bound, elements⟩
    exact ⟨bound, fun j => elements j.val j.isLt⟩

/-- Decide soundness and completeness, including the final empty-pattern offset. -/
def post (haystack needle : Array UInt8) (result : Array Nat) : Prop :=
  (∀ k : Fin result.size, matchAt haystack needle (result.getD k.val 0)) ∧
    (∀ i : Fin (haystack.size + 1), matchAt haystack needle i.val →
      ∃ k : Fin result.size, result.getD k.val 0 = i.val)

/-- Compute the finite candidate predicate. -/
instance postDecidable (haystack needle : Array UInt8) (result : Array Nat) :
    Decidable (post haystack needle result) :=
  inferInstanceAs (Decidable ((∀ _ : Fin result.size, _) ∧
    (∀ _ : Fin (haystack.size + 1), _ → ∃ _ : Fin result.size, _)))

/-- Preserve the original precondition exactly. -/
theorem pre_equiv (haystack needle : Array UInt8) :
    pre haystack needle ↔ kmpSearch_precond haystack needle := by
  rfl

/-- A match's size bound makes the original completeness quantifier finite. -/
theorem post_equiv (haystack needle : Array UInt8) (result : Array Nat)
    (h : kmpSearch_precond haystack needle) :
    post haystack needle result ↔ kmpSearch_postcond haystack needle result h := by
  constructor
  · rintro ⟨sound, complete⟩
    constructor
    · intro k hk
      exact (match_equiv _ _ _).mp (sound ⟨k, hk⟩)
    · intro i hi
      have bound : i < haystack.size + 1 := by
        have := hi.1
        omega
      obtain ⟨k, hk⟩ := complete ⟨i, bound⟩ ((match_equiv _ _ _).mpr hi)
      exact ⟨k.val, k.isLt, hk⟩
  · rintro ⟨sound, complete⟩
    constructor
    · intro k
      exact (match_equiv _ _ _).mpr (sound k.val k.isLt)
    · intro i hi
      obtain ⟨k, hk, eq⟩ := complete i.val ((match_equiv _ _ _).mp hi)
      exact ⟨⟨k, hk⟩, eq⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a byte without modular reduction of malformed values. -/
def byte (j : Lean.Json) : Except String UInt8 := do
  let n ← natural j
  if n < 256 then pure n.toUInt8 else throw "byte outside UInt8"

/-- Decode explicit bytes or a repeated-byte array with an exact natural size. -/
def bytes (j : Lean.Json) : Except String (Array UInt8) := do
  match j.getArr? with
  | .ok values => values.mapM byte
  | .error _ =>
    let size ← natural (← j.getObjVal? "size")
    let value ← byte (← j.getObjVal? "repeat")
    pure (Array.replicate size value)

/-- Decode one candidate and independently decide both original contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let haystack ← bytes (← input.getObjVal? "haystack")
  let needle ← bytes (← input.getObjVal? "needle")
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM natural
  let accepted := decide (pre haystack needle)
  pure (verdict id accepted (if accepted then some (decide (post haystack needle result)) else none))

end DiffTest

/-- Interpret the KMP shard through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
