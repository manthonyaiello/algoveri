/-! Finite decisions for the unchanged lowest common ancestor contracts. -/

namespace DiffTest

/-- Enumerate the labels stored in a finite tree. -/
def values : Node → Finset Nat
  | .nil => ∅
  | .node v l r => {v} ∪ values l ∪ values r

/-- Finite membership agrees with the original set view. -/
theorem values_membership (t : Node) (x : Nat) : x ∈ values t ↔ x ∈ view t := by
  induction t with
  | nil => simp [values, view]
  | node v l r ihl ihr => simp [values, view, ihl, ihr, or_assoc]

/-- Finite exclusion expresses disjointness of the original subtree views. -/
theorem disjoint_equiv (l r : Node) :
    (∀ x ∈ values l, x ∉ values r) ↔ view l ∩ view r = ∅ := by
  constructor
  · intro h
    apply Set.ext
    intro x
    constructor
    · rintro ⟨hl, hr⟩
      exact False.elim (h x ((values_membership l x).mpr hl) ((values_membership r x).mpr hr))
    · intro hx
      exact False.elim hx
  · intro h x hl hr
    have hx : x ∈ view l ∩ view r :=
      ⟨(values_membership l x).mp hl, (values_membership r x).mp hr⟩
    rw [h] at hx
    exact hx

/-- Decide distinctness by checking subtree label sets. -/
def distinct : Node → Bool
  | .nil => true
  | .node v l r => distinct l && distinct r && decide (v ∉ values l) &&
      decide (v ∉ values r) && decide (∀ x ∈ values l, x ∉ values r)

/-- The finite distinctness check agrees with the original recursive predicate. -/
theorem distinct_equiv (t : Node) : distinct t = true ↔ tree_distinct t := by
  induction t with
  | nil => simp [distinct, tree_distinct]
  | node v l r ihl ihr =>
    simp only [distinct, Bool.and_eq_true, decide_eq_true_eq, ihl, ihr,
      values_membership, ← disjoint_equiv, tree_distinct, and_assoc]

/-- Decide the original ancestor predicate by structural recursion. -/
instance ancestorDecidable (t : Node) (a b : Nat) : Decidable (is_ancestor t a b) :=
  match t with
  | .nil => inferInstanceAs (Decidable False)
  | .node v l r =>
    if h : v = a then by
      simp only [is_ancestor, ite_eq_left h]
      infer_instance
    else by
      simp only [is_ancestor, ite_eq_right h]
      letI := ancestorDecidable l a b
      letI := ancestorDecidable r a b
      infer_instance

/-- Every ancestor label belongs to the finite tree view. -/
theorem ancestor_member (t : Node) (a b : Nat) (h : is_ancestor t a b) :
    a ∈ values t := by
  induction t with
  | nil => exact False.elim h
  | node v l r ihl ihr =>
    by_cases hv : v = a
    · simp [values, hv]
    · simp only [is_ancestor, ite_eq_right hv] at h
      rcases h with hl | hr
      · simp [values, ihl hl]
      · simp [values, ihr hr]

/-- Decide input membership and unique labels. -/
def pre (t : Node) (p q : Nat) : Prop :=
  tree_contains t p = true ∧ tree_contains t q = true ∧ distinct t = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : Node) (p q : Nat) : Decidable (pre t p q) :=
  inferInstanceAs (Decidable (tree_contains t p = true ∧ tree_contains t q = true ∧ distinct t = true))

/-- Preserve the original comparison when both depth queries succeed. -/
def depthBound (dx da : Option Nat) : Prop :=
  match dx, da with
  | some x, some a => x ≤ a
  | _, _ => True

/-- Decide depth comparison for every pair of optional depths. -/
instance depthBoundDecidable (dx da : Option Nat) : Decidable (depthBound dx da) := by
  cases dx <;> cases da <;> unfold depthBound <;> infer_instance

/-- Decide validity and depth optimality by enumerating stored ancestor labels. -/
def post (t : Node) (p q : Nat) (result : Option Nat) : Prop :=
  match result with
  | none => False
  | some a => is_ancestor t a p ∧ is_ancestor t a q ∧
      ∀ x ∈ values t, is_ancestor t x p → is_ancestor t x q →
        depthBound (get_depth t x) (get_depth t a)

/-- Decide the finite output predicate. -/
instance postDecidable (t : Node) (p q : Nat) (result : Option Nat) :
    Decidable (post t p q result) := by
  cases result <;> unfold post <;> infer_instance

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : Node) (p q : Nat) :
    pre t p q ↔ lowest_common_ancestor_precond t p q := by
  simp only [pre, lowest_common_ancestor_precond, distinct_equiv]

/-- Restricting ancestor optimality to stored labels preserves the original postcondition. -/
theorem post_equiv (t : Node) (p q : Nat) (result : Option Nat)
    (h : lowest_common_ancestor_precond t p q) :
    post t p q result ↔ lowest_common_ancestor_postcond t p q result h := by
  cases result with
  | none => rfl
  | some a =>
    constructor
    · rintro ⟨hp, hq, hb⟩
      exact ⟨hp, hq, fun x hx hy => hb x (ancestor_member t x p hx) hx hy⟩
    · rintro ⟨hp, hq, hb⟩
      exact ⟨hp, hq, fun x _ hx hy => hb x hx hy⟩

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a tree using fuel derived from its JSON encoding length. -/
def tree : Nat → Lean.Json → Except String Node
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure .nil
  | fuel + 1, .arr nodes => do
    if nodes.size != 3 then throw "expected a three-field tree node"
    let value ← natural nodes[0]!
    let left ← tree fuel nodes[1]!
    let right ← tree fuel nodes[2]!
    pure (.node value left right)
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode a candidate ancestor and decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let encoded ← input.getObjVal? "tree"
  let t ← tree (encoded.compress.length + 1) encoded
  let p ← natural (← input.getObjVal? "p")
  let q ← natural (← input.getObjVal? "q")
  let candidate ← j.getObjVal? "candidate"
  let result : Option Nat ← if candidate == .null then pure none else do
    pure (some (← natural candidate))
  let accepted := decide (pre t p q)
  pure (verdict id accepted (if accepted then some (decide (post t p q result)) else none))

end DiffTest

/-- Interpret the ancestor judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
