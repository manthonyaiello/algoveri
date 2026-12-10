/-! Finite decisions for the unchanged least-discrete-logarithm contracts. -/

namespace DiffTest

/-- Decide the original modulus precondition. -/
def pre (g h p : UInt64) : Prop := discrete_log_naive_precond g h p

/-- Compute the input predicate. -/
instance preDecidable (g h p : UInt64) : Decidable (pre g h p) :=
  inferInstanceAs (Decidable (p.toNat > 1))

/-- Bound the minimality and absence quantifiers by their original endpoints. -/
def post (g h p : UInt64) (result : Option UInt64) : Prop :=
  match result with
  | some x => is_discrete_log g.toNat h.toNat p.toNat x.toNat ∧ x.toNat < p.toNat ∧
      ∀ k : Fin x.toNat, ¬ is_discrete_log g.toNat h.toNat p.toNat k.val
  | none => ∀ k : Fin p.toNat, ¬ is_discrete_log g.toNat h.toNat p.toNat k.val

/-- Compute the modular equation and finite candidate quantifiers. -/
instance postDecidable (g h p : UInt64) (result : Option UInt64) :
    Decidable (post g h p result) := by
  cases result with
  | none => exact inferInstanceAs (Decidable (∀ k : Fin p.toNat, ¬ (_ = _)))
  | some x => exact inferInstanceAs
      (Decidable ((_ = _) ∧ x.toNat < p.toNat ∧ ∀ k : Fin x.toNat, ¬ (_ = _)))

/-- The executable precondition is the original predicate. -/
theorem pre_equiv (g h p : UInt64) : pre g h p ↔ discrete_log_naive_precond g h p := by
  rfl

/-- Finite quantification preserves both branches for every valid original input. -/
theorem post_equiv (g h p : UInt64) (result : Option UInt64)
    (hpre : discrete_log_naive_precond g h p) :
    post g h p result ↔ discrete_log_naive_postcond g h p result hpre := by
  cases result with
  | none =>
    constructor
    · intro finite k hk
      exact finite ⟨k, hk⟩
    · intro original k
      exact original k.val k.isLt
  | some x =>
    constructor
    · rintro ⟨equation, bound, least⟩
      exact ⟨equation, bound, fun k hk => least ⟨k, hk⟩⟩
    · rintro ⟨equation, bound, least⟩
      exact ⟨equation, bound, fun k => least k.val k.isLt⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an unsigned scalar with the original Lean type's full range. -/
def unsigned64 (j : Lean.Json) : Except String UInt64 := do
  let n ← natural j
  if n < 2^64 then pure (UInt64.ofNat n) else throw "outside UInt64"

/-- Decode a candidate and decide the original contracts through their finite forms. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let g ← unsigned64 (← input.getObjVal? "g")
  let h ← unsigned64 (← input.getObjVal? "h")
  let p ← unsigned64 (← input.getObjVal? "p")
  let candidate ← j.getObjVal? "candidate"
  let result ← match candidate with
    | .null => pure none
    | value => do pure (some (← unsigned64 value))
  let accepted := decide (pre g h p)
  pure (verdict id accepted (if accepted then some (decide (post g h p result)) else none))

end DiffTest

/-- Run the discrete-logarithm judge in Lean's interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
