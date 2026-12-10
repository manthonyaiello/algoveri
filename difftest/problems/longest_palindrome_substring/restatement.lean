/-! Finite decisions for longest-palindromic-substring contracts. -/

namespace DiffTest

/-- Decide the original sequence-size precondition. -/
def pre (s : Array UInt8) : Prop := s.size ≤ 1000000

/-- Compute the size predicate. -/
instance preDecidable (s : Array UInt8) : Decidable (pre s) :=
  inferInstanceAs (Decidable (s.size ≤ 1000000))

/-- Compare every symmetric byte using indices below the supplied length. -/
def palindrome (s : Array UInt8) (start len : Nat) : Prop :=
  ∀ i : Fin len, s.getD (start + i.val) 0 = s.getD (start + len - 1 - i.val) 0

/-- Compute the finite palindrome predicate. -/
instance palindromeDecidable (s : Array UInt8) (start len : Nat) :
    Decidable (palindrome s start len) :=
  inferInstanceAs (Decidable (∀ _ : Fin len, _))

/-- Bound the candidate first, then compare it with every valid finite slice. -/
def post (s : Array UInt8) (result : Nat × Nat) : Prop :=
  result.1 + result.2 ≤ s.size ∧ palindrome s result.1 result.2 ∧
    (∀ i l : Fin (s.size + 1), i.val + l.val ≤ s.size →
      palindrome s i.val l.val → l.val ≤ result.2)

/-- Compute the postcondition with short-circuiting at the range check. -/
instance postDecidable (s : Array UInt8) (result : Nat × Nat) :
    Decidable (post s result) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ _ : Fin (s.size + 1), _))

/-- Finite byte comparisons express the original palindrome proposition. -/
theorem palindrome_equiv (s : Array UInt8) (start len : Nat) :
    palindrome s start len ↔ is_palindrome_slice s start len := by
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h i
    exact h i.val i.isLt

/-- The executable precondition is the unchanged original size bound. -/
theorem pre_equiv (s : Array UInt8) :
    pre s ↔ longest_palindromic_substring_precond s := by
  rfl

/-- The finite candidate predicate is equivalent to the original postcondition. -/
theorem post_equiv (s : Array UInt8) (result : Nat × Nat)
    (h : longest_palindromic_substring_precond s) :
    post s result ↔ longest_palindromic_substring_postcond s result h := by
  rcases result with ⟨start, len⟩
  change (start + len ≤ s.size ∧ palindrome s start len ∧ _) ↔
    (is_valid_subrange s start len ∧ is_palindrome_slice s start len ∧ _)
  constructor
  · rintro ⟨bound, pal, maximal⟩
    refine ⟨bound, (palindrome_equiv s start len).mp pal, ?_⟩
    intro i l valid hp
    have hi : i < s.size + 1 := by unfold is_valid_subrange at valid; omega
    have hl : l < s.size + 1 := by unfold is_valid_subrange at valid; omega
    exact maximal ⟨i, hi⟩ ⟨l, hl⟩ valid ((palindrome_equiv s i l).mpr hp)
  · rintro ⟨bound, pal, maximal⟩
    refine ⟨bound, (palindrome_equiv s start len).mpr pal, ?_⟩
    intro i l valid hp
    exact maximal i.val l.val valid ((palindrome_equiv s i.val l.val).mp hp)

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a byte, retaining the original UInt8 domain. -/
def byte (j : Lean.Json) : Except String UInt8 := do
  let n ← natural j
  if n < 256 then pure (UInt8.ofNat n) else throw "byte exceeds UInt8"

/-- Decode explicit bytes or a repeated byte for large size-bound probes. -/
def bytes (j : Lean.Json) : Except String (Array UInt8) := do
  match j.getArr? with
  | .ok values => values.mapM byte
  | .error _ =>
    let count ← natural (← j.getObjVal? "repeat")
    let value ← byte (← j.getObjVal? "value")
    pure (Array.replicate count value)

/-- Decode a candidate pair and independently decide its two contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let s ← bytes (← input.getObjVal? "s")
  let candidate ← j.getObjVal? "candidate"
  let start ← natural (← candidate.getObjVal? "start")
  let len ← natural (← candidate.getObjVal? "length")
  let accepted := decide (pre s)
  pure (verdict id accepted (if accepted then some (decide (post s (start, len))) else none))

end DiffTest

/-- Run the interpreted substring judge through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
