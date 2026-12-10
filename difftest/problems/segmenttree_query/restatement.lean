/-! Finite decisions for segment-tree maximum queries. -/

namespace DiffTest

/-- Check interval alignment and stored maxima by descending the finite tree. -/
def segment : Node → Bool
  | .mk v lo hi l r =>
      decide (0 ≤ lo ∧ lo < hi ∧ 0 ≤ v) &&
      match l, r with
      | some a, some b =>
          decide (a.low = lo ∧ a.high = (lo + hi) / 2 ∧
            b.low = (lo + hi) / 2 ∧ b.high = hi ∧ v = max a.val b.val) &&
          segment a && segment b
      | none, none => decide (hi = lo + 1)
      | _, _ => false
termination_by t => sizeOf t
decreasing_by all_goals simp_all; omega

/-- The finite recursive check agrees with the original invariant. -/
theorem segment_equiv (t : Node) : segment t = true ↔ is_segment_tree t := by
  obtain ⟨v, lo, hi, l, r⟩ := t
  cases l with
  | none =>
      cases r <;> simp only [segment] <;> rw [is_segment_tree] <;>
        simp [Node.low, Node.high, Node.val, Node.left, Node.right, and_assoc]
  | some a =>
      cases r with
      | none =>
          simp only [segment]
          rw [is_segment_tree]
          simp [Node.low, Node.high, Node.val, Node.left, Node.right]
      | some b =>
          simp only [segment]
          rw [is_segment_tree]
          simp only [Bool.and_eq_true, decide_eq_true_eq,
            Node.low, Node.high, Node.val, Node.left, Node.right]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [segment_equiv a, segment_equiv b]
          tauto
termination_by sizeOf t
decreasing_by all_goals simp_all; omega

/-- Decide the recursive invariant and query containment constraints. -/
def pre (t : Node) (ql qr : Int) : Prop :=
  segment t = true ∧ ql < qr ∧ t.low ≤ ql ∧ qr ≤ t.high

/-- Compute the input predicate using the finite recursive check. -/
instance preDecidable (t : Node) (ql qr : Int) : Decidable (pre t ql qr) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Enumerate the finite query interval for domination and attainment. -/
def post (t : Node) (ql qr result : Int) : Prop :=
  0 ≤ result ∧
  (∀ k ∈ Finset.Ico ql qr, tree_view_at t k ≤ result) ∧
  (∃ k ∈ Finset.Ico ql qr, tree_view_at t k = result)

/-- Compute both finite interval quantifiers. -/
instance postDecidable (t : Node) (ql qr result : Int) : Decidable (post t ql qr result) :=
  inferInstanceAs (Decidable (_ ∧ (∀ _ ∈ Finset.Ico ql qr, _) ∧
    (∃ _ ∈ Finset.Ico ql qr, _)))

/-- The finite precondition agrees with the unchanged original. -/
theorem pre_equiv (t : Node) (ql qr : Int) : pre t ql qr ↔ query_precond t ql qr := by
  simp only [pre, query_precond, segment_equiv]

/-- Finite integer interval membership preserves both original quantifiers. -/
theorem post_equiv (t : Node) (ql qr result : Int) (h : query_precond t ql qr) :
    post t ql qr result ↔ query_postcond t ql qr result h := by
  simp only [post, query_postcond, Finset.mem_Ico, and_imp,
    and_assoc, ge_iff_le]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode five-field tree nodes with fuel derived from their serialized size. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, .arr fields => do
      if fields.size != 5 then throw "expected a five-field tree node"
      let v ← integer fields[0]!
      let lo ← integer fields[1]!
      let hi ← integer fields[2]!
      let l ← tree fuel fields[3]!
      let r ← tree fuel fields[4]!
      pure (some (.mk v lo hi l r))
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode and judge one candidate maximum. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let encoded ← input.getObjVal? "tree"
  let some t ← tree (encoded.compress.length + 1) encoded | throw "expected a root node"
  let ql ← integer (← input.getObjVal? "ql")
  let qr ← integer (← input.getObjVal? "qr")
  let result ← integer (← j.getObjVal? "candidate")
  let accepted := decide (pre t ql qr)
  pure (verdict id accepted (if accepted then some (decide (post t ql qr result)) else none))

end DiffTest

/-- Interpret each query through the shared case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
