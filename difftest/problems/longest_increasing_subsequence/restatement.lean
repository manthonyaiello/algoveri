/-! Finite decisions of increasing-subsequence length contracts. -/

namespace DiffTest

/-- Decide the total input predicate. -/
def pre (_seq : List Int) : Prop := True

/-- Decide the total precondition. -/
instance preDecidable (seq : List Int) : Decidable (pre seq) :=
  inferInstanceAs (Decidable True)

/-- Check increasing indices, membership bounds and increasing values finitely. -/
def valid (seq : List Int) (sub : List Nat) : Prop :=
  sub.Pairwise (· < ·) ∧ (∀ i ∈ sub, i < seq.length) ∧
    sub.Pairwise (fun i j => seq.getD i 0 < seq.getD j 0)

/-- Decide all three finite validity clauses. -/
instance validDecidable (seq : List Int) (sub : List Nat) : Decidable (valid seq sub) :=
  inferInstanceAs (Decidable (sub.Pairwise (· < ·) ∧ (∀ i ∈ sub, i < seq.length) ∧
    sub.Pairwise (fun i j => seq.getD i 0 < seq.getD j 0)))

/-- Finite pairwise checks agree with the original index quantifiers. -/
theorem valid_equiv (seq : List Int) (sub : List Nat) :
    valid seq sub ↔ is_valid_is seq sub := by
  have hn : sub.Pairwise (· < ·) ↔ inc_nat sub := by
    rw [List.pairwise_iff_getElem]
    simp only [inc_nat]
    aesop
  have hv : sub.Pairwise (fun i j => seq.getD i 0 < seq.getD j 0) ↔ inc_vals seq sub := by
    rw [List.pairwise_iff_getElem]
    simp only [inc_vals]
    aesop
  simp only [valid, is_valid_is, hn, hv]

/-- Every valid increasing index list occurs among the range's sublists. -/
theorem valid_enumerated (seq : List Int) (sub : List Nat) (h : valid seq sub) :
    sub ∈ (List.range seq.length).sublists := by
  apply List.mem_sublists.mpr
  have hp := List.subperm_of_subset h.1.nodup (fun i hi => List.mem_range.mpr (h.2.1 i hi))
  exact List.sublist_of_subperm_of_pairwise hp h.1 List.pairwise_lt_range

/-- Decide the upper bound and attainment over all finite index subsets. -/
def post (seq : List Int) (result : Nat) : Prop :=
  (∀ sub ∈ (List.range seq.length).sublists, valid seq sub → sub.length ≤ result) ∧
  (∃ sub ∈ (List.range seq.length).sublists, valid seq sub ∧ sub.length = result)

/-- Decide the finite universal and existential clauses. -/
instance postDecidable (seq : List Int) (result : Nat) : Decidable (post seq result) :=
  inferInstanceAs (Decidable (
    (∀ sub ∈ (List.range seq.length).sublists, valid seq sub → sub.length ≤ result) ∧
    (∃ sub ∈ (List.range seq.length).sublists, valid seq sub ∧ sub.length = result)))

/-- The finite input predicate is equivalent to the original. -/
theorem pre_equiv (seq : List Int) : pre seq ↔ longest_increasing_subsequence_precond seq :=
  Iff.rfl

/-- Enumerating increasing index subsets preserves both original postcondition clauses. -/
theorem post_equiv (seq : List Int) (result : Nat)
    (h : longest_increasing_subsequence_precond seq) :
    post seq result ↔ longest_increasing_subsequence_postcond seq result h := by
  constructor
  · rintro ⟨upper, sub, member, hv, heq⟩
    exact ⟨fun s hs => upper s (valid_enumerated seq s ((valid_equiv seq s).mpr hs))
      ((valid_equiv seq s).mpr hs), ⟨sub, (valid_equiv seq sub).mp hv, heq⟩⟩
  · rintro ⟨upper, sub, hv, heq⟩
    have hf := (valid_equiv seq sub).mpr hv
    exact ⟨fun s _ hs => upper s ((valid_equiv seq s).mp hs),
      ⟨sub, valid_enumerated seq sub hf, hf, heq⟩⟩

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (seq : List Int) (result : Nat) (sub : List Nat) (competitor : Bool) : Prop :=
  valid seq sub ∧ (if competitor then sub.length ≤ result else sub.length = result)

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (seq : List Int) (result : Nat) (sub : List Nat) (competitor : Bool) : Decidable (certificate seq result sub competitor) := by
  unfold certificate
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (seq : List Int) (result : Nat) (sub : List Nat) (competitor : Bool) :
    certificate seq result sub competitor ↔ is_valid_is seq sub ∧ (if competitor then sub.length ≤ result else sub.length = result) := by
  exact and_congr (valid_equiv seq sub) Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a vector and candidate and decide both finite contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let elements ← (← input.getObjVal? "seq").getArr?
  let seq ← elements.toList.mapM integer
  let result ← natural (← j.getObjVal? "candidate")
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post seq result))
    | .ok supplied => do
      let sub ← (← supplied.getArr?).toList.mapM natural
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate seq result sub (kind == "lemma")))
  pure (verdict id (decide (pre seq)) (some checked))

end DiffTest

/-- Interpret independently framed contract candidates. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
