/-! Finite decisions of the unchanged colored-tree deletion contracts. -/

namespace DiffTest

/-- Collect the finitely many stored values, ignoring multiplicity. -/
def values : Node → Finset Int
  | .Empty => ∅
  | .Tree _ v l r => values l ∪ values r ∪ {v}

/-- Finite membership agrees with the original set view. -/
theorem values_membership (t : Node) (x : Int) :
    x ∈ values t ↔ x ∈ view t := by
  induction t with
  | Empty => simp [values, view]
  | Tree c v l r ihl ihr => simp [values, view, ihl, ihr]

/-- Decide strict subtree ordering by enumerating each finite node-value view. -/
def ordered : Node → Bool
  | .Empty => true
  | .Tree _ v l r =>
    decide (∀ x ∈ values l, x < v) && ordered l &&
      decide (∀ x ∈ values r, x > v) && ordered r

/-- The executable ordering predicate agrees with the original recursive one. -/
theorem ordered_equiv (t : Node) : ordered t = true ↔ is_bst t := by
  induction t with
  | Empty => simp [ordered, is_bst]
  | Tree c v l r ihl ihr =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, is_bst, and_assoc]

/-- Decide the restriction on a red left child's own left link. -/
def leftOK : Node → Bool
  | .Tree .Red _ ll _ => decide (¬ is_red ll)
  | _ => true

/-- The finite left-link check agrees with the original pattern match. -/
theorem leftOK_equiv (l : Node) : leftOK l = true ↔
    (match l with | .Tree .Red _ ll _ => ¬ is_red ll | _ => True) := by
  cases l with
  | Empty => simp [leftOK]
  | Tree c v ll lr => cases c <;> simp [leftOK]

/-- Decide the recursive restrictions on red links. -/
def redOK : Node → Bool
  | .Empty => true
  | .Tree _ _ l r =>
    redOK l && redOK r && decide (¬ is_red r) && leftOK l

/-- The finite color decision agrees with the original recursive predicate. -/
theorem redOK_equiv (t : Node) : redOK t = true ↔ satisfies_red_props t := by
  induction t with
  | Empty => simp [redOK, satisfies_red_props]
  | Tree c v l r ihl ihr =>
    simp only [redOK, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      leftOK_equiv, satisfies_red_props, and_assoc]

/-- Decide ordering, black height and red-link restrictions together. -/
def valid (t : Node) : Bool :=
  ordered t && decide (black_height t ≠ -1) && redOK t

/-- The finite invariant agrees with the unchanged original invariant. -/
theorem valid_equiv (t : Node) : valid t = true ↔ is_llrbt t := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, ordered_equiv,
    redOK_equiv, is_llrbt, and_assoc]

/-- Decide the original input invariant. -/
def pre (t : Node) (_v : Int) : Prop := valid t = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : Node) (v : Int) : Decidable (pre t v) :=
  inferInstanceAs (Decidable (valid t = true))

/-- Decide the output invariant and exact deletion membership. -/
def post (t : Node) (v : Int) (result : Node) : Prop :=
  valid result = true ∧ values result = values t \ {v}

/-- Decide the finite output predicate. -/
instance postDecidable (t : Node) (v : Int) (result : Node) :
    Decidable (post t v result) :=
  inferInstanceAs (Decidable (valid result = true ∧ values result = values t \ {v}))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : Node) (v : Int) : pre t v ↔ delete_precond t :=
  valid_equiv t

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (t : Node) (v : Int) (result : Node)
    (h : delete_precond t) : post t v result ↔ delete_postcond t v result h := by
  constructor
  · rintro ⟨ho, hv⟩
    refine ⟨(valid_equiv result).mp ho, ?_⟩
    apply Set.ext
    intro x
    have hx := Finset.ext_iff.mp hv x
    simpa only [Finset.mem_sdiff, Finset.mem_singleton, values_membership,
      Set.mem_sdiff, Set.mem_singleton_iff] using hx
  · rintro ⟨ho, hv⟩
    refine ⟨(valid_equiv result).mpr ho, ?_⟩
    apply Finset.ext
    intro x
    have hx := Set.ext_iff.mp hv x
    simpa only [Finset.mem_sdiff, Finset.mem_singleton, values_membership,
      Set.mem_sdiff, Set.mem_singleton_iff] using hx

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a finite tree using fuel bounded by the serialized JSON size. -/
def tree : Nat → Lean.Json → Except String Node
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .Empty
  | fuel + 1, .arr nodes => do
    if nodes.size != 4 then throw "expected a four-field tree node"
    let color ← match (← nodes[0]!.getStr?) with
      | "R" => pure Color.Red
      | "B" => pure Color.Black
      | _ => throw "expected R or B"
    let value ← integer nodes[1]!
    let left ← tree fuel nodes[2]!
    let right ← tree fuel nodes[3]!
    pure (.Tree color value left right)
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode one colored-tree deletion candidate and decide both contracts. -/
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

/-- Interpret the colored-tree deletion judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
