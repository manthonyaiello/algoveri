/-! Finite decisions for the union-find root-linking contracts. -/

namespace DiffTest

/-- Enumerate the stored forest invariant over its declared length. -/
def valid (uf : UnionFind) : Prop :=
  uf.parent.length = uf.len ∧ uf.rank.length = uf.len ∧
  ∀ i : Fin uf.len,
    let p := uf.parent.getD i.val 0
    p < uf.len ∧ uf.rank.getD i.val 0 < uf.len ∧
      (p ≠ i.val → uf.rank.getD i.val 0 < uf.rank.getD p 0)

/-- Decide the finite invariant. -/
instance validDecidable (uf : UnionFind) : Decidable (valid uf) := by
  unfold valid
  infer_instance

/-- Finite enumeration covers exactly the indices in the original invariant. -/
theorem valid_equiv (uf : UnionFind) : valid uf ↔ uf.is_valid := by
  unfold valid UnionFind.is_valid
  constructor
  · rintro ⟨hp, hr, hi⟩
    exact ⟨hp, hr, fun i h => hi ⟨i, h⟩⟩
  · rintro ⟨hp, hr, hi⟩
    exact ⟨hp, hr, fun i => hi i.val i.isLt⟩

/-- Decide validity, index bounds and the two root equalities. -/
def pre (uf : UnionFind) (i j : Nat) : Prop :=
  valid uf ∧ i < uf.len ∧ j < uf.len ∧
    uf.parent.getD i 0 = i ∧ uf.parent.getD j 0 = j

/-- Decide the finite input predicate. -/
instance preDecidable (uf : UnionFind) (i j : Nat) : Decidable (pre uf i j) := by
  unfold pre
  infer_instance

/-- Decide result validity, size, merged representatives and the bounded root frame. -/
def post (uf : UnionFind) (i j : Nat) (result : UnionFind) : Prop :=
  valid result ∧ result.len = uf.len ∧
    UnionFind.spec_find result i = UnionFind.spec_find result j ∧
    (∀ k : Fin uf.len, k.val ≠ i ∧ k.val ≠ j →
      uf.parent.getD k.val 0 = k.val → result.parent.getD k.val 0 = k.val)

/-- Decide the finite output predicate. -/
instance postDecidable (uf : UnionFind) (i j : Nat) (result : UnionFind) :
    Decidable (post uf i j result) := by
  unfold post
  infer_instance

/-- The finite input predicate agrees with the unchanged original. -/
theorem pre_equiv (uf : UnionFind) (i j : Nat) :
    pre uf i j ↔ UnionFind.link_roots_precond uf i j := by
  simp only [pre, UnionFind.link_roots_precond, valid_equiv]

/-- The finite output predicate agrees with the unchanged original on valid inputs. -/
theorem post_equiv (uf : UnionFind) (i j : Nat) (result : UnionFind)
    (h : UnionFind.link_roots_precond uf i j) :
    post uf i j result ↔ UnionFind.link_roots_postcond uf i j result h := by
  simp only [post, UnionFind.link_roots_postcond, valid_equiv]
  constructor
  · rintro ⟨hv, hl, hm, hf⟩
    exact ⟨hv, hl, hm, fun k hk => hf ⟨k, hk.1⟩ ⟨hk.2.1, hk.2.2⟩⟩
  · rintro ⟨hv, hl, hm, hf⟩
    exact ⟨hv, hl, hm, fun k hk => hf k.val ⟨k.isLt, hk.1, hk.2⟩⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a natural-valued vector. -/
def naturals (j : Lean.Json) : Except String (List Nat) := do
  let entries ← j.getArr?
  return (← entries.mapM natural).toList

/-- Decode both vectors and the independently stored Lean length. -/
def forest (j : Lean.Json) : Except String UnionFind := do
  let parent ← naturals (← j.getObjVal? "parent")
  let rank ← naturals (← j.getObjVal? "rank")
  let len ← natural (← j.getObjVal? "len")
  return ⟨parent, rank, len⟩

/-- Decode one candidate and independently decide its two contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let uf ← forest (← input.getObjVal? "uf")
  let i ← natural (← input.getObjVal? "i")
  let k ← natural (← input.getObjVal? "j")
  let result ← forest (← j.getObjVal? "candidate")
  let accepted := decide (pre uf i k)
  return verdict id accepted (if accepted then some (decide (post uf i k result)) else none)

end DiffTest

/-- Interpret root-linking cases through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
