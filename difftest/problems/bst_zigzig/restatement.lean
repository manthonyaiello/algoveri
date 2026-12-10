/-! Finite decisions of the unchanged tree zig-zig contracts. -/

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

/-- Recognize a root, left child and left-left grandchild. -/
def spine : BinarySearchTree → Bool
  | .Node _ (.Node _ (.Node _ _ _) _) _ => true
  | _ => false

/-- Decide ordering and the required three-node spine. -/
def pre (t : BinarySearchTree) : Prop := ordered t = true ∧ spine t = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : BinarySearchTree) : Decidable (pre t) :=
  inferInstanceAs (Decidable (ordered t = true ∧ spine t = true))

/-- Decide ordering, value preservation and the promoted root value. -/
def post (t result : BinarySearchTree) : Prop :=
  ordered result = true ∧ values result = values t ∧
    get_val result = get_val (get_left (get_left t).get!).get!

/-- Decide the finite output predicate. -/
instance postDecidable (t result : BinarySearchTree) : Decidable (post t result) :=
  inferInstanceAs (Decidable (ordered result = true ∧ values result = values t ∧
    get_val result = get_val (get_left (get_left t).get!).get!))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : BinarySearchTree) : pre t ↔ zigzig_precond t := by
  cases t with
  | Empty => simp [pre, spine, zigzig_precond, BinarySearchTree.is_node]
  | Node v l r =>
    cases l with
    | Empty => simp [pre, spine, zigzig_precond, get_left, BinarySearchTree.is_node]
    | Node p ll lr =>
      cases ll <;>
        simp [pre, spine, zigzig_precond, get_left, BinarySearchTree.is_node, ordered_equiv]

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (t result : BinarySearchTree) (h : zigzig_precond t) :
    post t result ↔ zigzig_postcond t result h := by
  have sets : values result = values t ↔ view result = view t := by
    constructor
    · intro hv
      apply Set.ext
      intro x
      simpa only [values_membership] using (Finset.ext_iff.mp hv x)
    · intro hv
      apply Finset.ext
      intro x
      simpa only [values_membership] using (Set.ext_iff.mp hv x)
  exact and_congr (ordered_equiv result) (and_congr sets Iff.rfl)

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

/-- Decode one tree zig-zig candidate and decide both contracts. -/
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

/-- Interpret the tree zig-zig judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
