/-! Finite decisions of the unchanged tree membership search contracts. -/

namespace DiffTest

/-- Collect the finitely many stored values, ignoring multiplicity. -/
def values : BinarySearchTree → Finset Int
  | .Empty => ∅
  | .Node v l r => values l ∪ values r ∪ {v}

/-- Finite membership agrees with the original set view. -/
theorem values_membership (t : BinarySearchTree) (x : Int) :
    x ∈ values t ↔ x ∈ view t := by
  induction t with
  | Empty => simp [values, view]
  | Node v l r ihl ihr => simp [values, view, ihl, ihr]

/-- Decide strict subtree ordering by enumerating each finite node-value view. -/
def ordered : BinarySearchTree → Bool
  | .Empty => true
  | .Node v l r =>
    decide (∀ x ∈ values l, x < v) && ordered l &&
      decide (∀ x ∈ values r, x > v) && ordered r

/-- The executable ordering predicate agrees with the original recursive one. -/
theorem ordered_equiv (t : BinarySearchTree) : ordered t = true ↔ is_bst t := by
  induction t with
  | Empty => simp [ordered, is_bst]
  | Node v l r ihl ihr =>
    simpa only [ordered, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, is_bst, and_assoc] using (Iff.rfl : is_bst (.Node v l r) ↔ is_bst (.Node v l r))

/-- Decide whether the input is a strict BST. -/
def pre (t : BinarySearchTree) (_v : Int) : Prop := ordered t = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : BinarySearchTree) (v : Int) : Decidable (pre t v) :=
  inferInstanceAs (Decidable (ordered t = true))

/-- Decide whether the Boolean candidate equals finite membership. -/
def post (t : BinarySearchTree) (v : Int) (result : Bool) : Prop :=
  result = decide (v ∈ values t)

/-- Decide the finite output predicate. -/
instance postDecidable (t : BinarySearchTree) (v : Int) (result : Bool) :
    Decidable (post t v result) :=
  inferInstanceAs (Decidable (result = decide (v ∈ values t)))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : BinarySearchTree) (v : Int) : pre t v ↔ search_precond t v :=
  ordered_equiv t

/-- Finite membership decides the unchanged original Boolean postcondition. -/
theorem post_equiv (t : BinarySearchTree) (v : Int) (result : Bool)
    (h : search_precond t v) : post t v result ↔ search_postcond t v result h := by
  cases result <;> by_cases hm : v ∈ values t <;>
    simp_all [post, search_postcond, ← values_membership]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a finite tree using fuel bounded by the serialized JSON size. -/
def tree : Nat → Lean.Json → Except String BinarySearchTree
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .Empty
  | fuel + 1, .arr nodes => do
    if nodes.size != 3 then throw "expected a three-field tree node"
    let value ← integer nodes[0]!
    let left ← tree fuel nodes[1]!
    let right ← tree fuel nodes[2]!
    pure (.Node value left right)
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode one tree membership search candidate and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let v ← integer (← input.getObjVal? "v")
  let result ← candidate.getBool?
  let accepted := decide (pre t v)
  pure (verdict id accepted (if accepted then some (decide (post t v result)) else none))

end DiffTest

/-- Interpret the tree membership search judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
