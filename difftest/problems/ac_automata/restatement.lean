/-! Finite decisions for byte-pattern occurrence contracts. -/

namespace DiffTest

/-- Enumerate each bounded natural as an element of Fin. -/
theorem all_fin (n : Nat) (p : Nat → Prop) :
    (∀ i : Fin n, p i) ↔ (∀ i, i < n → p i) := by
  constructor
  · intro h i hi; exact h ⟨i, hi⟩
  · intro h i; exact h i i.isLt

/-- Enumerate each bounded witness as an element of Fin. -/
theorem some_fin (n : Nat) (p : Nat → Prop) :
    (∃ i : Fin n, p i) ↔ (∃ i, i < n ∧ p i) := by
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, i.isLt, hi⟩
  · rintro ⟨i, hi, hp⟩; exact ⟨⟨i, hi⟩, hp⟩

/-- Decide input sizes and every pattern's size. -/
def pre (h : Array UInt8) (ps : Array (Array UInt8)) : Prop :=
  h.size < 1000000 ∧ ps.size > 0 ∧ ps.size < 1000000 ∧
    ∀ i : Fin ps.size, (ps.getD i #[]).size < 1000000

/-- Supply an executable decision of the finite input predicate. -/
instance preDecidable (h : Array UInt8) (ps : Array (Array UInt8)) : Decidable (pre h ps) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ∀ i : Fin ps.size, _))

/-- Decide an occurrence by checking all needle positions. -/
def occurs (h p : Array UInt8) (s : Nat) : Prop :=
  s + p.size ≤ h.size ∧ ∀ i : Fin p.size, h.getD (s + i) 0 = p.getD i 0

/-- Supply an executable decision of an occurrence. -/
instance occursDecidable (h p : Array UInt8) (s : Nat) : Decidable (occurs h p s) :=
  inferInstanceAs (Decidable (s + p.size ≤ h.size ∧
    ∀ i : Fin p.size, h.getD (s + i) 0 = p.getD i 0))

/-- Finite byte comparison is the original occurrence predicate. -/
theorem occurs_equiv (h p : Array UInt8) (s : Nat) : occurs h p s ↔ matches_at h p s := by
  exact and_congr Iff.rfl (all_fin p.size _)

/-- Decide soundness and completeness on finite pattern, offset and result domains. -/
def post (h : Array UInt8) (ps : Array (Array UInt8)) (r : Array (Nat × Nat)) : Prop :=
  (∀ k : Fin r.size, let pair := r.getD k (0, 0)
    pair.1 < ps.size ∧ occurs h (ps.getD pair.1 #[]) pair.2) ∧
  (∀ pid : Fin ps.size, ∀ idx : Fin (h.size + 1),
    occurs h (ps.getD pid #[]) idx →
      ∃ k : Fin r.size, r.getD k (0, 0) = (pid.val, idx.val))

/-- Supply an executable decision of both finite output clauses. -/
instance postDecidable (h : Array UInt8) (ps : Array (Array UInt8)) (r : Array (Nat × Nat)) :
    Decidable (post h ps r) :=
  inferInstanceAs (Decidable (
    (∀ k : Fin r.size, (r.getD k (0, 0)).1 < ps.size ∧
      occurs h (ps.getD (r.getD k (0, 0)).1 #[]) (r.getD k (0, 0)).2) ∧
    ∀ pid : Fin ps.size, ∀ idx : Fin (h.size + 1),
      occurs h (ps.getD pid #[]) idx →
      ∃ k : Fin r.size, r.getD k (0, 0) = (pid.val, idx.val)))

/-- The finite input predicate is equivalent to the unchanged original. -/
theorem pre_equiv (h : Array UInt8) (ps : Array (Array UInt8)) :
    pre h ps ↔ ac_automata_search_precond h ps := by
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (all_fin ps.size _)))

/-- Matching implies a finite offset bound, including an empty needle. -/
theorem match_bound (h p : Array UInt8) (s : Nat) (hm : matches_at h p s) : s < h.size + 1 := by
  have := hm.1
  omega

/-- Finite output checking is equivalent to both original clauses. -/
theorem post_equiv (h : Array UInt8) (ps : Array (Array UInt8)) (r : Array (Nat × Nat))
    (hp : ac_automata_search_precond h ps) : post h ps r ↔ ac_automata_search_postcond h ps r hp := by
  constructor
  · rintro ⟨hs, hc⟩
    constructor
    · intro k hk
      exact ⟨(hs ⟨k, hk⟩).1, (occurs_equiv _ _ _).mp (hs ⟨k, hk⟩).2⟩
    · intro pid idx hpid hm
      obtain ⟨k, hk⟩ := hc ⟨pid, hpid⟩ ⟨idx, match_bound _ _ _ hm⟩ ((occurs_equiv _ _ _).mpr hm)
      exact ⟨k, k.isLt, hk⟩
  · rintro ⟨hs, hc⟩
    constructor
    · intro k
      exact ⟨(hs k k.isLt).1, (occurs_equiv _ _ _).mpr (hs k k.isLt).2⟩
    · intro pid idx hm
      obtain ⟨k, hk, he⟩ := hc pid idx pid.isLt ((occurs_equiv _ _ _).mp hm)
      exact ⟨⟨k, hk⟩, he⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode arrays or compact repetitions without truncating byte values. -/
def sequence (decode : Lean.Json → Except String α) (j : Lean.Json) : Except String (Array α) := do
  match j with
  | .arr xs => xs.mapM decode
  | _ =>
    let count ← natural (← j.getObjVal? "repeat")
    let value ← decode (← j.getObjVal? "value")
    pure (Array.replicate count value)

/-- Decode a byte with the original UInt8 domain. -/
def byte (j : Lean.Json) : Except String UInt8 := do
  let n ← natural j
  if n > 255 then throw "byte outside UInt8"
  pure n.toUInt8

/-- Decode a pattern identifier and text offset. -/
def pair (j : Lean.Json) : Except String (Nat × Nat) := do
  let xs ← j.getArr?
  if xs.size != 2 then throw "expected pair"
  pure (← natural xs[0]!, ← natural xs[1]!)

/-- Decode and judge one candidate occurrence list. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let h ← sequence byte (← input.getObjVal? "haystack")
  let ps ← sequence (sequence byte) (← input.getObjVal? "patterns")
  let r ← sequence pair (← j.getObjVal? "candidate")
  let accepted := decide (pre h ps)
  pure (verdict id accepted (if accepted then some (decide (post h ps r)) else none))

end DiffTest

/-- Interpret the occurrence judge with per-case exception handling. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
