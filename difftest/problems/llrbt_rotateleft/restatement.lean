/-! Finite decisions of the colored-tree rotation contracts. -/

namespace DiffTest

/-- Decide equality of the two root colors. -/
instance colorDecidableEq : DecidableEq Color := fun a b =>
  match a, b with
  | .Red, .Red => isTrue rfl
  | .Black, .Black => isTrue rfl
  | .Red, .Black => isFalse (fun h => Color.noConfusion h)
  | .Black, .Red => isFalse (fun h => Color.noConfusion h)

/-- Enumerate the finitely many stored values. -/
def values : Node → Finset Int
  | .Empty => ∅
  | .Tree _ v l r => values l ∪ values r ∪ {v}

/-- Finite membership equals membership in the original set view. -/
theorem values_membership (t : Node) (x : Int) : x ∈ values t ↔ x ∈ view t := by
  induction t with
  | Empty => simp [values, view]
  | Tree c v l r ihl ihr => simp [values, view, ihl, ihr]

/-- Equality of the finite views equals equality of the original views. -/
theorem values_equality (a b : Node) : values a = values b ↔ view a = view b := by
  constructor
  · intro h
    apply Set.ext
    intro x
    simpa only [values_membership] using Finset.ext_iff.mp h x
  · intro h
    apply Finset.ext
    intro x
    simpa only [values_membership] using Set.ext_iff.mp h x

/-- Decide strict BST ordering using each subtree's finite view. -/
def ordered : Node → Bool
  | .Empty => true
  | .Tree _ v l r =>
    decide (∀ x ∈ values l, x < v) && ordered l &&
      decide (∀ x ∈ values r, x > v) && ordered r

/-- The finite ordering check equals the original recursive predicate. -/
theorem ordered_equiv (t : Node) : ordered t = true ↔ is_bst t := by
  induction t with
  | Empty => simp [ordered, is_bst]
  | Tree c v l r ihl ihr =>
    simpa only [ordered, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, is_bst, and_assoc] using
      (Iff.rfl : is_bst (.Tree c v l r) ↔ is_bst (.Tree c v l r))

/-- Require an existing root with a red right child. -/
def pre (t : Node) : Prop :=
  match t with
  | .Empty => False
  | .Tree _ _ _ r => is_red r = true

/-- Decide the root and right-child input check. -/
instance preDecidable (t : Node) : Decidable (pre t) := by
  cases t <;> unfold pre <;> infer_instance

/-- Check root-color transfer and a red left child. -/
def colors : Node → Node → Bool
  | .Tree c _ _ _, .Tree c' _ l' _ => decide (c' = c) && is_red l'
  | _, _ => false

/-- Decide the original implication with finite view and ordering checks. -/
def post (t result : Node) : Prop :=
  (values result = values t ∧ ordered t = true) →
    ordered result = true ∧ colors t result = true ∧
      (black_height t ≠ -1 → black_height result = black_height t)

/-- Decide every finite output clause, including the implication antecedent. -/
instance postDecidable (t result : Node) : Decidable (post t result) :=
  inferInstanceAs (Decidable ((values result = values t ∧ ordered t = true) →
    ordered result = true ∧ colors t result = true ∧
      (black_height t ≠ -1 → black_height result = black_height t)))

/-- The finite input check equals the unchanged original precondition. -/
theorem pre_equiv (t : Node) : pre t ↔ rotate_left_precond t := by
  cases t <;> rfl

/-- The finite postcondition preserves the original implication grouping. -/
theorem post_equiv (t result : Node) (h : rotate_left_precond t) :
    post t result ↔ rotate_left_postcond t result h := by
  cases t with
  | Empty => simp [rotate_left_precond] at h
  | Tree c v l r =>
    cases result with
    | Empty => simp [post, rotate_left_postcond, colors, values_equality, ordered_equiv]
    | Tree c' v' l' r' =>
      cases l' with
      | Empty => simp [post, rotate_left_postcond, colors, is_red, values_equality, ordered_equiv]
      | Tree cl vl ll rl =>
        cases cl <;>
          simp [post, rotate_left_postcond, colors, is_red, values_equality, ordered_equiv,
            Bool.and_eq_true, and_assoc]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a colored tree within the fuel supplied by its JSON encoding size. -/
def tree : Nat → Lean.Json → Except String Node
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .Empty
  | fuel + 1, .arr fields => do
    if fields.size != 4 then throw "expected color, value and two children"
    let color ← fields[0]!.getStr?
    let c ← match color with
      | "R" => pure Color.Red
      | "B" => pure Color.Black
      | _ => throw "expected R or B"
    let v ← integer fields[1]!
    let l ← tree fuel fields[2]!
    let r ← tree fuel fields[3]!
    pure (.Tree c v l r)
  | _ + 1, _ => throw "expected null or a colored tree node"

/-- Decode and judge one input tree and one candidate output. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let result ← tree (candidate.compress.length + 1) candidate
  let accepted := decide (pre t)
  pure (verdict id accepted (if accepted then some (decide (post t result)) else none))

end DiffTest

/-- Interpret the colored-tree judge with an exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
