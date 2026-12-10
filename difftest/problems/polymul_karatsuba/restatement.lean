/-! Finite decisions for the original polynomial multiplication contracts. -/

namespace DiffTest

/-- Search the finite range containing every power-of-two exponent witness. -/
def power (n : Nat) : Prop := ∃ k : Fin (n + 1), 2 ^ k.val = n

/-- Decide the bounded exponent search. -/
instance powerDecidable (n : Nat) : Decidable (power n) :=
  inferInstanceAs (Decidable (∃ _ : Fin (n + 1), _))

/-- Every natural exponent is bounded by its power of two. -/
theorem exponent_bound (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (2 : Nat) ^ k := pow_pos (by decide) _
    simp only [pow_succ]
    omega

/-- Bounded search preserves the original unbounded existential. -/
theorem power_equiv (n : Nat) : power n ↔ ∃ k : Nat, 2 ^ k = n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.val, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨k, by have := exponent_bound k; omega⟩, hk⟩

/-- Decide lengths, powers and the finite coefficient bounds. -/
def pre (a b : List Int) : Prop :=
  a.length > 0 ∧ b.length > 0 ∧ a.length + b.length ≤ 1000 ∧
  power a.length ∧ power b.length ∧ a.length = b.length ∧
  (∀ c ∈ a, -1000000 ≤ c ∧ c ≤ 1000000) ∧
  (∀ c ∈ b, -1000000 ≤ c ∧ c ≤ 1000000)

/-- Compute the finite input predicate. -/
instance preDecidable (a b : List Int) : Decidable (pre a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Preserve the actual convolution fold at each finite output index. -/
def post (a b result : List Int) : Prop :=
  result.length = a.length + b.length - 1 ∧
  ∀ k : Fin result.length,
    result.getD k.val 0 = (List.range (k.val + 1)).foldl (fun acc i =>
      if i < a.length ∧ k.val - i < b.length then
        acc + a.getD i 0 * b.getD (k.val - i) 0 else acc) 0

/-- Compute the length and finite convolution checks. -/
instance postDecidable (a b result : List Int) : Decidable (post a b result) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin result.length, _))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (a b : List Int) : pre a b ↔ karatsuba_mul_precond a b := by
  simp only [pre, karatsuba_mul_precond, power_equiv]

/-- Finite output indices cover exactly the original coefficient quantifier. -/
theorem post_equiv (a b result : List Int) (h : karatsuba_mul_precond a b) :
    post a b result ↔ karatsuba_mul_postcond a b result h := by
  constructor
  · rintro ⟨length, coeffs⟩
    exact ⟨length, fun k hk => coeffs ⟨k, hk⟩⟩
  · rintro ⟨length, coeffs⟩
    exact ⟨length, fun k => coeffs k.val k.isLt⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode polynomial inputs and a candidate, then decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let a ← (← (← input.getObjVal? "a").getArr?).mapM integer
  let b ← (← (← input.getObjVal? "b").getArr?).mapM integer
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM integer
  let accepted := decide (pre a.toList b.toList)
  pure (verdict id accepted
    (if accepted then some (decide (post a.toList b.toList result.toList)) else none))

end DiffTest

/-- Interpret polynomial candidate records through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
