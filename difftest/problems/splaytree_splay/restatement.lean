/-! Finite decisions of the unchanged root-access contracts. -/

namespace DiffTest

open SplayTree

/-- Collect the finitely many stored values, ignoring multiplicity. -/
def values : SplayTree → Finset Int
  | .empty => ∅
  | .node v l r => values l ∪ values r ∪ {v}

/-- Finite membership agrees with the original set view. -/
theorem values_membership (t : SplayTree) (x : Int) :
    x ∈ values t ↔ x ∈ view t := by
  induction t with
  | empty => simp [values, view]
  | node v l r ihl ihr => simp [values, view, ihl, ihr]

/-- Decide strict ordering over the finite subtree values. -/
def ordered : SplayTree → Bool
  | .empty => true
  | .node v l r =>
    decide (∀ x ∈ values l, x < v) && ordered l &&
      decide (∀ x ∈ values r, x > v) && ordered r

/-- The executable ordering predicate agrees with the original recursive one. -/
theorem ordered_equiv (t : SplayTree) : ordered t = true ↔ is_bst t := by
  induction t with
  | empty => simp [ordered, is_bst]
  | node v l r ihl ihr =>
    simpa only [ordered, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, is_bst, and_assoc] using
      (Iff.rfl : is_bst (.node v l r) ↔ is_bst (.node v l r))

/-- Equality of the finite views is equivalent to equality of the original views. -/
theorem views_equiv (a b : SplayTree) : values a = values b ↔ view a = view b := by
  constructor
  · intro h
    apply Set.ext
    intro x
    simpa only [values_membership] using Finset.ext_iff.mp h x
  · intro h
    apply Finset.ext
    intro x
    simpa only [values_membership] using Set.ext_iff.mp h x

/-- Require a nonempty strict BST as input. -/
def pre (t : SplayTree) (_v : Int) : Prop := t.is_node = true ∧ ordered t = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : SplayTree) (v : Int) : Decidable (pre t v) :=
  inferInstanceAs (Decidable (t.is_node = true ∧ ordered t = true))

/-- Preserve the nonempty BST and its values, rooting a present search value. -/
def post (t : SplayTree) (v : Int) (result : SplayTree) : Prop :=
  result.is_node = true ∧ ordered result = true ∧ values result = values t ∧
    (v ∈ values t → result.val = some v)

/-- Decide the finite output predicate. -/
instance postDecidable (t : SplayTree) (v : Int) (result : SplayTree) :
    Decidable (post t v result) :=
  inferInstanceAs (Decidable (result.is_node = true ∧ ordered result = true ∧
    values result = values t ∧ (v ∈ values t → result.val = some v)))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : SplayTree) (v : Int) : pre t v ↔ splay_precond t v := by
  simp only [pre, splay_precond, ordered_equiv]

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (t : SplayTree) (v : Int) (result : SplayTree)
    (h : splay_precond t v) : post t v result ↔ splay_postcond t v result h := by
  simp only [post, splay_postcond, ordered_equiv, views_equiv, values_membership]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a finite tree with fuel bounded by the serialized JSON size. -/
def tree : Nat → Lean.Json → Except String SplayTree
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .empty
  | fuel + 1, .arr nodes => do
    if nodes.size != 3 then throw "expected a three-field tree node"
    let value ← integer nodes[0]!
    let left ← tree fuel nodes[1]!
    let right ← tree fuel nodes[2]!
    pure (.node value left right)
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode a candidate and decide both finite contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let v ← integer (← input.getObjVal? "v")
  let result ← tree (candidate.compress.length + 1) candidate
  let accepted := decide (pre t v)
  pure (verdict id accepted (if accepted then some (decide (post t v result)) else none))

end DiffTest

/-- Interpret root-access candidates through the shared per-case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
