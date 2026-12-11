/-! Finite decisions of the unchanged right-rotation contracts. -/

namespace DiffTest

/-- Decide equality of the original two colors. -/
instance colorDecidableEq : DecidableEq Color := fun a b =>
  match a, b with
  | .Red, .Red => isTrue rfl
  | .Black, .Black => isTrue rfl
  | .Red, .Black => isFalse (by intro h; cases h)
  | .Black, .Red => isFalse (by intro h; cases h)

/-- Decide whether the original tree has a root. -/
instance nonemptyDecidable (t : Node) : Decidable (is_not_empty t) := by
  cases t <;> unfold is_not_empty <;> infer_instance

/-- Collect the finitely many stored values without multiplicity. -/
def values : Node → Finset Int
  | .Empty => ∅
  | .Tree _ v l r => values l ∪ values r ∪ {v}

/-- Finite membership agrees with the original set view. -/
theorem values_membership (t : Node) (x : Int) : x ∈ values t ↔ x ∈ view t := by
  induction t with
  | Empty => simp [values, view]
  | Tree c v l r ihl ihr => simp [values, view, ihl, ihr]

/-- Equality of finite views agrees with equality of the original sets. -/
theorem values_eq_equiv (a b : Node) : values a = values b ↔ view a = view b := by
  constructor
  · intro h
    apply Set.ext
    intro x
    simpa only [values_membership] using Finset.ext_iff.mp h x
  · intro h
    apply Finset.ext
    intro x
    simpa only [values_membership] using Set.ext_iff.mp h x

/-- Decide strict subtree ordering by enumerating finite node-value views. -/
def ordered : Node → Bool
  | .Empty => true
  | .Tree _ v l r =>
    decide (∀ x ∈ values l, x < v) && ordered l &&
      decide (∀ x ∈ values r, x > v) && ordered r

/-- Executable ordering agrees with the original recursive predicate. -/
theorem ordered_equiv (t : Node) : ordered t = true ↔ is_bst t := by
  induction t with
  | Empty => simp [ordered, is_bst]
  | Tree c v l r ihl ihr =>
    simpa only [ordered, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, is_bst, and_assoc] using
      (Iff.rfl : is_bst (.Tree c v l r) ↔ is_bst (.Tree c v l r))

/-- Decide root existence and left-child redness exactly as the original. -/
def pre (t : Node) : Prop :=
  match t with
  | .Tree _ _ l _ => is_red l = true
  | _ => False

/-- Decide the finite input predicate. -/
instance preDecidable (t : Node) : Decidable (pre t) := by
  unfold pre
  cases t <;> dsimp <;> infer_instance

/-- Express the original red-right-child pattern as a decidable proposition. -/
def red_child : Node → Prop
  | .Tree .Red _ _ _ => True
  | _ => False

/-- Decide the red-child pattern by inspecting the node and its color. -/
instance redChildDecidable (t : Node) : Decidable (red_child t) := by
  cases t with
  | Empty => exact isFalse id
  | Tree c v l r => cases c <;> dsimp [red_child] <;> infer_instance

/-- Decide the original implication, preserving its view-equality antecedent. -/
def post (t result : Node) : Prop :=
  values result = values t ∧ ordered t = true → ordered result = true ∧
  match result, t with
  | .Tree c' _ _ r', .Tree c _ _ _ =>
      c' = c ∧
      red_child r' ∧
      (black_height t ≠ -1 → black_height result = black_height t)
  | _, _ => False

/-- Decide the finite output predicate for arbitrary candidate shapes. -/
instance postDecidable (t result : Node) : Decidable (post t result) := by
  unfold post
  cases result <;> cases t <;> dsimp <;> infer_instance

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : Node) : pre t ↔ rotate_right_precond t := by
  cases t <;> rfl

/-- The finite postcondition is equivalent on every originally admitted input. -/
theorem post_equiv (t result : Node) (h : rotate_right_precond t) :
    post t result ↔ rotate_right_postcond t result h := by
  cases t <;> cases result <;>
    simp only [post, rotate_right_postcond, values_eq_equiv, ordered_equiv, red_child]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a colored tree using fuel derived from its serialized JSON size. -/
def tree : Nat → Lean.Json → Except String Node
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .Empty
  | fuel + 1, .arr fields => do
    if fields.size != 4 then throw "expected a four-field colored tree node"
    let value ← integer fields[0]!
    let red ← fields[1]!.getBool?
    let left ← tree fuel fields[2]!
    let right ← tree fuel fields[3]!
    pure (.Tree (if red then .Red else .Black) value left right)
  | _ + 1, _ => throw "expected null or a colored tree node"

/-- Decode one right-rotation candidate and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let initial ← (← j.getObjVal? "input").getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let result ← tree (candidate.compress.length + 1) candidate
  let accepted := decide (pre t)
  pure (verdict id accepted (if accepted then some (decide (post t result)) else none))

end DiffTest

/-- Interpret the right-rotation judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
