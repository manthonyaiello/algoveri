/-! Finite decisions of the original union-find lookup contracts. -/

namespace DiffTest

/-- Enumerate the bounds and increasing-rank edges of a concrete forest. -/
def valid (uf : UnionFind) : Prop :=
  uf.parent.length = uf.rank.length ∧
    ∀ i : Fin uf.len,
      let p := uf.parent.getD i.val 0
      p < uf.len ∧ uf.rank.getD i.val 0 < uf.len ∧
        (p ≠ i.val → uf.rank.getD i.val 0 < uf.rank.getD p 0)

/-- Decide the finite forest invariant. -/
instance validDecidable (uf : UnionFind) : Decidable (valid uf) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin uf.len, _))

/-- Finite validity is equivalent to the original unbounded guarded quantifier. -/
theorem valid_equiv (uf : UnionFind) : valid uf ↔ uf.is_valid := by
  constructor
  · rintro ⟨hl, hv⟩
    exact ⟨hl, fun i hi => hv ⟨i, hi⟩⟩
  · rintro ⟨hl, hv⟩
    exact ⟨hl, fun i => hv i.val i.isLt⟩

/-- Decide forest validity and the queried node's bound. -/
def pre (uf : UnionFind) (i : Nat) : Prop := valid uf ∧ i < uf.len

/-- Compute the finite input predicate. -/
instance preDecidable (uf : UnionFind) (i : Nat) : Decidable (pre uf i) :=
  inferInstanceAs (Decidable (valid uf ∧ i < uf.len))

/-- Decide output validity, representative, stability, length and ranks. -/
def post (uf : UnionFind) (i : Nat) (result : Nat × UnionFind) : Prop :=
  valid result.2 ∧ result.1 = uf.spec_find i ∧
    (∀ j : Fin uf.len, result.2.spec_find j.val = uf.spec_find j.val) ∧
    result.2.len = uf.len ∧ result.2.rank = uf.rank

/-- Compute each output clause on the concrete candidate. -/
instance postDecidable (uf : UnionFind) (i : Nat) (result : Nat × UnionFind) :
    Decidable (post uf i result) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (∀ _ : Fin uf.len, _) ∧ _ ∧ _))

/-- The finite precondition agrees with the unchanged original. -/
theorem pre_equiv (uf : UnionFind) (i : Nat) : pre uf i ↔ uf.find_precond i := by
  exact and_congr (valid_equiv uf) Iff.rfl

/-- The finite postcondition agrees with every original clause. -/
theorem post_equiv (uf : UnionFind) (i : Nat) (result : Nat × UnionFind)
    (h : uf.find_precond i) : post uf i result ↔ uf.find_postcond i result h := by
  rcases result with ⟨root, output⟩
  constructor
  · rintro ⟨hv, hr, hs, hl, hk⟩
    exact ⟨(valid_equiv output).mp hv, hr, fun j hj => hs ⟨j, hj⟩, hl, hk⟩
  · rintro ⟨hv, hr, hs, hl, hk⟩
    exact ⟨(valid_equiv output).mpr hv, hr, fun j => hs j.val j.isLt, hl, hk⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode parent and rank vectors without machine bounds. -/
def forest (j : Lean.Json) : Except String UnionFind := do
  let parent ← (← (← j.getObjVal? "parent").getArr?).mapM natural
  let rank ← (← (← j.getObjVal? "rank").getArr?).mapM natural
  pure ⟨parent.toList, rank.toList⟩

/-- Decode one candidate and decide both original contract restatements. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let uf ← forest input
  let i ← natural (← input.getObjVal? "i")
  let candidate ← j.getObjVal? "candidate"
  let output ← forest candidate
  let root ← natural (← candidate.getObjVal? "root")
  let accepted := decide (pre uf i)
  pure (verdict id accepted (if accepted then some (decide (post uf i (root, output))) else none))

end DiffTest

/-- Interpret union-find candidates with independent exception boundaries. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
