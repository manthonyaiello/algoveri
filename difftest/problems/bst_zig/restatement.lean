/-! Finite decisions of the unchanged right-rotation contracts. -/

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

/-- Decide strict subtree ordering over finite node-value views. -/
def ordered : BinarySearchTree → Bool
  | .Empty => true
  | .Node v l r =>
    decide (∀ x ∈ values l, x < v) && ordered l &&
      decide (∀ x ∈ values r, x > v) && ordered r

/-- Executable ordering agrees with the original recursive predicate. -/
theorem ordered_equiv (t : BinarySearchTree) : ordered t = true ↔ is_bst t := by
  induction t with
  | Empty => simp [ordered, is_bst]
  | Node v l r ihl ihr =>
    simpa only [ordered, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, is_bst, and_assoc] using
        (Iff.rfl : is_bst (.Node v l r) ↔ is_bst (.Node v l r))

/-- Decide whether a tree has a root node. -/
def node : BinarySearchTree → Bool
  | .Empty => false
  | .Node _ _ _ => true

/-- Executable shape agrees with the original node predicate. -/
theorem node_equiv (t : BinarySearchTree) : node t = true ↔ t.is_node := by
  cases t <;> simp [node, BinarySearchTree.is_node]

/-- Decide the original optional left-child shape without changing its defaults. -/
def leftNode (t : BinarySearchTree) : Bool :=
  match get_left t with
  | some l => node l
  | none => false

/-- Decide input ordering and the required root and left child. -/
def pre (t : BinarySearchTree) : Prop :=
  ordered t = true ∧ node t = true ∧ leftNode t = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : BinarySearchTree) : Decidable (pre t) :=
  inferInstanceAs (Decidable (ordered t = true ∧ node t = true ∧ leftNode t = true))

/-- Decide membership, ordering and each original structural output clause. -/
def post (t result : BinarySearchTree) : Prop :=
  ordered result = true ∧ values result = values t ∧
  get_val result = get_val (get_left t).get! ∧
  node (get_right result).get! = true ∧
  get_val (get_right result).get! = get_val t

/-- Decide the finite output predicate. -/
instance postDecidable (t result : BinarySearchTree) : Decidable (post t result) :=
  inferInstanceAs (Decidable (ordered result = true ∧ values result = values t ∧
    get_val result = get_val (get_left t).get! ∧
    node (get_right result).get! = true ∧
    get_val (get_right result).get! = get_val t))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : BinarySearchTree) : pre t ↔ zig_precond t := by
  unfold pre zig_precond
  rw [ordered_equiv, node_equiv]
  cases t with
  | Empty => simp [leftNode, get_left]
  | Node v l r => simp only [leftNode, get_left, node_equiv]

/-- The finite postcondition is equivalent for every valid input and candidate. -/
theorem post_equiv (t result : BinarySearchTree) (h : zig_precond t) :
    post t result ↔ zig_postcond t result h := by
  have hv : values result = values t ↔ view result = view t := by
    constructor
    · intro he
      apply Set.ext
      intro x
      simpa only [values_membership] using Finset.ext_iff.mp he x
    · intro he
      apply Finset.ext
      intro x
      simpa only [values_membership] using Set.ext_iff.mp he x
  unfold post zig_postcond
  rw [ordered_equiv, hv, node_equiv]

/-- The right-root value clause implies right-child existence for valid inputs. -/
theorem right_value_requires_node (t result : BinarySearchTree) (h : zig_precond t)
    (hv : get_val (get_right result).get! = get_val t) :
    BinarySearchTree.is_node (get_right result).get! := by
  cases t with
  | Empty => exact False.elim h.2.1
  | Node v l r =>
    cases hc : (get_right result).get! with
    | Empty => simp [hc, get_val] at hv
    | Node w a b => trivial

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a finite tree using fuel bounded by its serialized JSON size. -/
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

/-- Decode a rotation candidate and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let initial ← (← j.getObjVal? "input").getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let result ← tree (candidate.compress.length + 1) candidate
  let accepted := decide (pre t)
  pure (verdict id accepted (if accepted then some (decide (post t result)) else none))

end DiffTest

/-- Interpret the rotation judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
