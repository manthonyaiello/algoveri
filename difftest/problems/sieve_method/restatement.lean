/-! Finite decisions for the unchanged primality flag contracts. -/

namespace DiffTest

/-- Preserve the original bound on the half-open sieve interval. -/
def pre (n : Nat) : Prop := n ≤ 100000

/-- Decide the interval bound. -/
instance preDecidable (n : Nat) : Decidable (pre n) :=
  inferInstanceAs (Decidable (n ≤ 100000))

/-- Test primality by enumerating all potential proper divisors. -/
def prime (i : Nat) : Prop :=
  i > 1 ∧ ∀ d : Fin i, 1 < d.val → i % d.val ≠ 0

/-- Decide the finite divisor predicate. -/
instance primeDecidable (i : Nat) : Decidable (prime i) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin i, _))

/-- Preserve result length and the primality flag at every finite index. -/
def post (n : Nat) (result : Array Bool) : Prop :=
  result.size = n ∧ ∀ i : Fin n, (result.getD i.val false = true ↔ prime i.val)

/-- Decide candidate length and finite flag correctness. -/
instance postDecidable (n : Nat) (result : Array Bool) : Decidable (post n result) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin n, _))

/-- The executable input predicate equals the original precondition. -/
theorem pre_equiv (n : Nat) : pre n ↔ sieve_of_eratosthenes_precond n := by
  rfl

/-- Finite indices and divisors express exactly the original postcondition. -/
theorem post_equiv (n : Nat) (result : Array Bool)
    (h : sieve_of_eratosthenes_precond n) :
    post n result ↔ sieve_of_eratosthenes_postcond n result h := by
  constructor
  · rintro ⟨size, flags⟩
    refine ⟨size, ?_⟩
    intro i hi
    constructor
    · intro flag
      obtain ⟨large, divisors⟩ := (flags ⟨i, hi⟩).mp flag
      exact ⟨large, fun d hd => divisors ⟨d, hd.2⟩ hd.1⟩
    · rintro ⟨large, divisors⟩
      exact (flags ⟨i, hi⟩).mpr ⟨large, fun d hd => divisors d.val ⟨hd, d.isLt⟩⟩
  · rintro ⟨size, flags⟩
    refine ⟨size, ?_⟩
    intro i
    constructor
    · intro flag
      obtain ⟨large, divisors⟩ := (flags i.val i.isLt).mp flag
      exact ⟨large, fun d hd => divisors d.val ⟨hd, d.isLt⟩⟩
    · rintro ⟨large, divisors⟩
      exact (flags i.val i.isLt).mpr ⟨large, fun d hd => divisors ⟨d, hd.2⟩ hd.1⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an interval and candidate Boolean vector and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let n ← natural (← input.getObjVal? "n")
  let result ← (← (← j.getObjVal? "candidate").getArr?).mapM Lean.Json.getBool?
  let accepted := decide (pre n)
  pure (verdict id accepted (if accepted then some (decide (post n result)) else none))

end DiffTest

/-- Run the interpreted sieve contract judge. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
