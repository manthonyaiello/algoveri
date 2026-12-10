/-! Finite decisions for segment-tree construction contracts. -/

namespace DiffTest

/-- Check the invariant by traversing the finite candidate structure. -/
def segmentCheck : Node → Bool
  | .mk v lo hi left right =>
    decide (0 ≤ lo ∧ lo < hi ∧ 0 ≤ v) &&
      match left, right with
      | some l, some r =>
        decide (l.low = lo ∧ l.high = (lo + hi) / 2 ∧
          r.low = (lo + hi) / 2 ∧ r.high = hi) &&
        segmentCheck l && segmentCheck r && decide (v = max l.val r.val)
      | none, none => decide (hi = lo + 1)
      | _, _ => false
termination_by t => sizeOf t
decreasing_by all_goals simp_wf; omega

/-- The structural decision agrees with the original recursive invariant. -/
theorem segmentCheck_equiv (t : Node) : segmentCheck t = true ↔ is_segment_tree t := by
  cases t with
  | mk v lo hi left right =>
    cases left with
    | none =>
      cases right <;> simp [segmentCheck, is_segment_tree, Node.low, Node.high, Node.val,
        Node.left, Node.right, and_assoc]
    | some left =>
      cases right with
      | none =>
        simp [segmentCheck, is_segment_tree, Node.low, Node.high, Node.val, Node.left, Node.right]
      | some right =>
        rw [segmentCheck, is_segment_tree]
        simp only [Node.low, Node.high, Node.val, Node.left, Node.right,
          Bool.and_eq_true, decide_eq_true_eq, segmentCheck_equiv left,
          segmentCheck_equiv right, and_assoc] <;>
          simp only [decide_eq_true_eq, and_assoc]
termination_by sizeOf t
decreasing_by all_goals simp_wf; omega

/-- Decide nonnegative, increasing input endpoints. -/
def pre (l r : Int) : Prop := 0 ≤ l ∧ l < r

/-- Decide the finite input predicate. -/
instance preDecidable (l r : Int) : Decidable (pre l r) :=
  inferInstanceAs (Decidable (0 ≤ l ∧ l < r))

/-- Enumerate the half-open integer interval in the output contract. -/
def post (l r : Int) (result : Node) : Prop :=
  segmentCheck result = true ∧ result.low = l ∧ result.high = r ∧
    ∀ k ∈ Finset.Ico l r, tree_view_at result k = 0

/-- Decide the invariant, endpoints and finitely many initialized values. -/
instance postDecidable (l r : Int) (result : Node) : Decidable (post l r result) :=
  inferInstanceAs (Decidable (segmentCheck result = true ∧ result.low = l ∧ result.high = r ∧
    ∀ k ∈ Finset.Ico l r, tree_view_at result k = 0))

/-- The executable input predicate is the original input predicate. -/
theorem pre_equiv (l r : Int) : pre l r ↔ build_precond l r := Iff.rfl

/-- Finite interval membership is exactly the original quantified guard. -/
theorem post_equiv (l r : Int) (result : Node) (h : build_precond l r) :
    post l r result ↔ build_postcond l r result h := by
  simp only [post, build_postcond, segmentCheck_equiv, Finset.mem_Ico, and_imp]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a node with fuel bounded by its serialized length. -/
def tree : Nat → Lean.Json → Except String Node
  | 0, _ => throw "tree exceeds its encoding size"
  | fuel + 1, j => do
    let fields ← j.getArr?
    if fields.size != 5 then throw "expected five node fields"
    let value ← integer fields[0]!
    let low ← integer fields[1]!
    let high ← integer fields[2]!
    let left ← if fields[3]! == .null then pure none else some <$> tree fuel fields[3]!
    let right ← if fields[4]! == .null then pure none else some <$> tree fuel fields[4]!
    pure (.mk value low high left right)

/-- Decide both contracts for a single candidate segment tree. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let l ← integer (← input.getObjVal? "l")
  let r ← integer (← input.getObjVal? "r")
  let candidate ← j.getObjVal? "candidate"
  let result ← tree (candidate.compress.length + 1) candidate
  let accepted := decide (pre l r)
  pure (verdict id accepted (if accepted then some (decide (post l r result)) else none))

end DiffTest

/-- Interpret candidates through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
