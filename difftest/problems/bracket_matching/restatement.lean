/-! Finite decisions for byte-sequence parenthesis contracts. -/

namespace DiffTest

/-- Enumerate every prefix, including the empty and complete prefixes. -/
def prefixes (s : List UInt8) : Prop :=
  ∀ i : Fin (s.length + 1), total_weight (s.take i.val) ≥ 0

/-- Decide the finitely indexed prefix balances. -/
instance prefixesDecidable (s : List UInt8) : Decidable (prefixes s) :=
  inferInstanceAs (Decidable (∀ i : Fin (s.length + 1), total_weight (s.take i.val) ≥ 0))

/-- Finite prefix enumeration agrees with the original bounded quantifier. -/
theorem prefixes_equiv (s : List UInt8) : prefixes s ↔ valid_prefix_weights s := by
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩
  · intro h i
    exact h i.val (by omega)

/-- Decide zero final balance together with every prefix balance. -/
def matched (s : List UInt8) : Prop := total_weight s = 0 ∧ prefixes s

/-- Decide the finite matching predicate. -/
instance matchedDecidable (s : List UInt8) : Decidable (matched s) :=
  inferInstanceAs (Decidable (total_weight s = 0 ∧ prefixes s))

/-- Finite matching agrees with the original matching proposition. -/
theorem matched_equiv (s : List UInt8) : matched s ↔ is_matched s :=
  and_congr Iff.rfl (prefixes_equiv s)

/-- Retain the original sequence-length limit. -/
def pre (s : Array UInt8) : Prop := s.size ≤ 1000000

/-- Decide the input length bound. -/
instance preDecidable (s : Array UInt8) : Decidable (pre s) :=
  inferInstanceAs (Decidable (s.size ≤ 1000000))

/-- Compare the candidate Boolean with the finite matching proposition. -/
def post (s : Array UInt8) (result : Bool) : Prop :=
  (result = true ↔ matched s.toList)

/-- Decide the candidate's matching equivalence. -/
instance postDecidable (s : Array UInt8) (result : Bool) : Decidable (post s result) :=
  inferInstanceAs (Decidable (result = true ↔ matched s.toList))

/-- The input restatement is definitionally the unchanged precondition. -/
theorem pre_equiv (s : Array UInt8) : pre s ↔ bracket_match_precond s := Iff.rfl

/-- Propositional extensionality recovers the original proposition equality. -/
theorem post_equiv (s : Array UInt8) (result : Bool) (h : bracket_match_precond s) :
    post s result ↔ bracket_match_postcond s result h := by
  change (result = true ↔ matched s.toList) ↔ ((result = true) = is_matched s.toList)
  constructor
  · intro hp
    exact propext (hp.trans (matched_equiv s.toList))
  · intro hp
    exact (Iff.of_eq hp).trans (matched_equiv s.toList).symm

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a byte while rejecting values outside its original Lean type. -/
def byte (j : Lean.Json) : Except String UInt8 := do
  let n ← natural j
  if n > 255 then throw "byte exceeds 255"
  pure n.toUInt8

/-- Expand explicit bytes followed by a compact neutral-byte suffix. -/
def sequence (j : Lean.Json) : Except String (Array UInt8) := do
  let bytes ← (← (← j.getObjVal? "bytes").getArr?).mapM byte
  let zeros ← natural (← j.getObjVal? "zeros")
  pure (bytes ++ Array.replicate zeros 0)

/-- Decode a candidate and decide Post only after accepting Pre. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let s ← sequence (← j.getObjVal? "input")
  let result ← (← j.getObjVal? "candidate").getBool?
  let accepted := decide (pre s)
  pure (verdict id accepted (if accepted then some (decide (post s result)) else none))

end DiffTest

/-- Interpret framed candidates with the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
