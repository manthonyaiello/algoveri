/-! Finite decisions of the unchanged tree insertion contracts. -/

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

/-- Decide result ordering and exact insertion membership for any candidate shape. -/
def post (t : BinarySearchTree) (v : Int) (result : BinarySearchTree) : Prop :=
  ordered result = true ∧ values result = values t ∪ {v}

/-- Decide the finite output predicate. -/
instance postDecidable (t : BinarySearchTree) (v : Int) (result : BinarySearchTree) :
    Decidable (post t v result) :=
  inferInstanceAs (Decidable (ordered result = true ∧ values result = values t ∪ {v}))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : BinarySearchTree) (v : Int) : pre t v ↔ insert_precond t v :=
  ordered_equiv t

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (t : BinarySearchTree) (v : Int) (result : BinarySearchTree)
    (h : insert_precond t v) : post t v result ↔ insert_postcond t v result h := by
  constructor
  · rintro ⟨ho, hv⟩
    refine ⟨(ordered_equiv result).mp ho, ?_⟩
    apply Set.ext
    intro x
    have hx := Finset.ext_iff.mp hv x
    simpa only [Finset.mem_union, Finset.mem_singleton, values_membership,
      Set.mem_union, Set.mem_singleton_iff] using hx
  · rintro ⟨ho, hv⟩
    refine ⟨(ordered_equiv result).mpr ho, ?_⟩
    apply Finset.ext
    intro x
    have hx := Set.ext_iff.mp hv x
    simpa only [Finset.mem_union, Finset.mem_singleton, values_membership,
      Set.mem_union, Set.mem_singleton_iff] using hx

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

/-- Decode one tree insertion candidate and decide both contracts. -/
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

/-- Interpret the tree insertion judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
