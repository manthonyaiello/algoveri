/-! Finite interval decisions for point updates on segment trees. -/

namespace DiffTest

/-- Check ranges, nonnegative values, child partitions and stored maxima. -/
def valid : Node → Bool
  | .mk v lo hi l r =>
    decide (0 ≤ lo ∧ lo < hi ∧ 0 ≤ v) &&
    match l, r with
    | some l, some r =>
      decide (l.low = lo ∧ l.high = (lo + hi) / 2 ∧
        r.low = (lo + hi) / 2 ∧ r.high = hi ∧ v = max l.val r.val) &&
        valid l && valid r
    | none, none => decide (hi = lo + 1)
    | _, _ => false

/-- The recursive Boolean invariant agrees with the original predicate. -/
theorem valid_equiv : (t : Node) → (valid t = true ↔ is_segment_tree t)
  | .mk v lo hi l r => by
    rw [is_segment_tree]
    cases l with
    | none =>
      cases r <;> simp [valid, Node.low, Node.high, Node.val, Node.left, Node.right, and_assoc]
    | some left =>
      cases r with
      | none => simp [valid, Node.low, Node.high, Node.val, Node.left, Node.right]
      | some right =>
        have hl := valid_equiv left
        have hr := valid_equiv right
        simp only [valid, Node.low, Node.high, Node.val, Node.left, Node.right,
          Bool.and_eq_true, decide_eq_true_eq, hl, hr, and_assoc, and_left_comm, and_comm]
termination_by t => sizeOf t
decreasing_by all_goals simp_all; omega

/-- Decide the value, tree and update-index requirements. -/
def pre (t : Node) (idx v : Int) : Prop :=
  0 ≤ v ∧ valid t = true ∧ t.low ≤ idx ∧ idx < t.high

/-- Compute the finite input predicate. -/
instance preDecidable (t : Node) (idx v : Int) : Decidable (pre t idx v) :=
  inferInstanceAs (Decidable (0 ≤ v ∧ valid t = true ∧ t.low ≤ idx ∧ idx < t.high))

/-- Enumerate exactly the input interval when checking the pointwise frame. -/
def post (t : Node) (idx v : Int) (result : Node) : Prop :=
  valid result = true ∧ result.low = t.low ∧ result.high = t.high ∧
    ∀ k ∈ Finset.Ico t.low t.high,
      if k = idx then tree_view_at result k = v
      else tree_view_at result k = tree_view_at t k

/-- Compute candidate validity and the finite pointwise condition. -/
instance postDecidable (t : Node) (idx v : Int) (result : Node) :
    Decidable (post t idx v result) := by
  unfold post
  infer_instance

/-- The finite input contract is equivalent to the original contract. -/
theorem pre_equiv (t : Node) (idx v : Int) : pre t idx v ↔ modify_precond t idx v := by
  simp only [pre, modify_precond, valid_equiv]

/-- Interval membership is exactly the original bounded universal premise. -/
theorem post_equiv (t : Node) (idx v : Int) (result : Node)
    (h : modify_precond t idx v) : post t idx v result ↔ modify_postcond t idx v result h := by
  simp only [post, modify_postcond, valid_equiv, Finset.mem_Ico]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode optional children with fuel from the JSON encoding length. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, .arr fields => do
    if fields.size != 5 then throw "expected a five-field node"
    let v ← integer fields[0]!
    let lo ← integer fields[1]!
    let hi ← integer fields[2]!
    let l ← tree fuel fields[3]!
    let r ← tree fuel fields[4]!
    pure (some (.mk v lo hi l r))
  | _ + 1, _ => throw "expected null or a node"

/-- Require a nonempty root as in the original Node type. -/
def root (j : Lean.Json) : Except String Node := do
  match ← tree (j.compress.length + 1) j with
  | some t => pure t
  | none => throw "expected a root node"

/-- Decode one candidate and decide the two original contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let t ← root (← input.getObjVal? "tree")
  let idx ← integer (← input.getObjVal? "idx")
  let v ← integer (← input.getObjVal? "v")
  let result ← root (← j.getObjVal? "candidate")
  let accepted := decide (pre t idx v)
  pure (verdict id accepted (if accepted then some (decide (post t idx v result)) else none))

end DiffTest

/-- Interpret each candidate through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
