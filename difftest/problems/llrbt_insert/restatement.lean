/-! Finite decisions of the unchanged tree insertion contracts. -/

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

/-- Decide the recursive red-link restrictions on the finite tree. -/
def redOK : Node → Bool
  | .Empty => true
  | .Tree _ _ l r =>
    redOK l && redOK r && !is_red r &&
      (match l with
       | .Tree .Red _ ll _ => !is_red ll
       | _ => true)

/-- The finite red-link checks agree with the original structural predicate. -/
theorem redOK_equiv (t : Node) : redOK t = true ↔ satisfies_red_props t := by
  induction t with
  | Empty => simp [redOK, satisfies_red_props]
  | Tree c v l r ihl ihr =>
    simp only [redOK, Bool.and_eq_true, ihl, ihr, satisfies_red_props]
    cases hr : is_red r <;> cases l with
    | Empty => simp [hr, and_assoc]
    | Tree lc lv ll lr =>
      cases lc with
      | Black => simp [hr, and_assoc]
      | Red =>
        cases ll with
        | Empty => simp [hr, is_red, and_assoc]
        | Tree llc llv lll llr => cases llc <;> simp [hr, is_red, and_assoc]

/-- Decide ordering, black-height balance and red-link restrictions. -/
def valid (t : Node) : Prop :=
  ordered t = true ∧ black_height t ≠ -1 ∧ redOK t = true

/-- The finite validity predicate agrees with the original invariant. -/
theorem valid_equiv (t : Node) : valid t ↔ is_llrbt t := by
  simp only [valid, is_llrbt, ordered_equiv, redOK_equiv]

/-- Decide all finite tree validity checks. -/
instance validDecidable (t : Node) : Decidable (valid t) :=
  inferInstanceAs (Decidable (ordered t = true ∧ black_height t ≠ -1 ∧ redOK t = true))

/-- Decide whether the input satisfies every LLRBT invariant. -/
def pre (t : Node) (_v : Int) : Prop := valid t

/-- Decide the finite input predicate. -/
instance preDecidable (t : Node) (v : Int) : Decidable (pre t v) :=
  inferInstanceAs (Decidable (valid t))

/-- Decide result validity and exact insertion membership for any candidate shape. -/
def post (t : Node) (v : Int) (result : Node) : Prop :=
  valid result ∧ values result = values t ∪ {v}

/-- Decide the finite output predicate. -/
instance postDecidable (t : Node) (v : Int) (result : Node) :
    Decidable (post t v result) :=
  inferInstanceAs (Decidable (valid result ∧ values result = values t ∪ {v}))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : Node) (v : Int) : pre t v ↔ insert_precond t :=
  valid_equiv t

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (t : Node) (v : Int) (result : Node)
    (h : insert_precond t) : post t v result ↔ insert_postcond t v result h := by
  constructor
  · rintro ⟨ho, hv⟩
    refine ⟨(valid_equiv result).mp ho, ?_⟩
    apply Set.ext
    intro x
    have hx := Finset.ext_iff.mp hv x
    simpa only [Finset.mem_union, Finset.mem_singleton, values_membership,
      Set.mem_union, Set.mem_singleton_iff] using hx
  · rintro ⟨ho, hv⟩
    refine ⟨(valid_equiv result).mpr ho, ?_⟩
    apply Finset.ext
    intro x
    have hx := Set.ext_iff.mp hv x
    simpa only [Finset.mem_union, Finset.mem_singleton, values_membership,
      Set.mem_union, Set.mem_singleton_iff] using hx

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a finite tree using fuel bounded by the serialized JSON size. -/
def tree : Nat → Lean.Json → Except String Node
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .Empty
  | fuel + 1, .arr nodes => do
    if nodes.size != 4 then throw "expected a four-field tree node"
    let color ← nodes[0]!.getBool?
    let value ← integer nodes[1]!
    let left ← tree fuel nodes[2]!
    let right ← tree fuel nodes[3]!
    pure (.Tree (if color then .Red else .Black) value left right)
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
