/-! Finite decisions for byte-trie insertion. -/

namespace DiffTest

/-- Expand the attached child fold into the ordinary enumerated view. -/
theorem view_unfold (t : Node) : view t =
    (if t.is_end then {[]} else ∅) ∪
      (enumerate t.children).foldr (fun p acc => match p.2 with
        | some child => acc ∪ (view child).image (fun s => (p.1 : Int) :: s)
        | none => acc) ∅ := by
  rw [view.eq_def]
  have hmap : (enumerate t.children.attach).map (Prod.map id Subtype.val) = enumerate t.children := by
    simp only [enumerate, List.length_attach]
    rw [← List.zip_map]
    simp
  apply congrArg (fun s : Set (List Int) => (if t.is_end then {[]} else ∅) ∪ s)
  change (enumerate t.children.attach).foldr _ ∅ = (enumerate t.children).foldr _ ∅
  conv_rhs => rw [← hmap, List.foldr_map]
  congr 1
  funext p acc
  rcases p with ⟨idx, child⟩
  dsimp only [Prod.map, id]
  cases child.val <;> rfl

/-- A present enumerated child is smaller than its enclosing node. -/
theorem child_smaller (t : Node) (p : Nat × Option Node) (hp : p ∈ enumerate t.children)
    (child : Node) (hc : p.2 = some child) : sizeOf child < sizeOf t := by
  have hm := (List.of_mem_zip hp).2
  rw [hc] at hm
  have hs := List.sizeOf_lt_of_mem hm
  cases t
  simp_all [Node.children]
  omega

/-- Enumerate all stored keys as a finite set. -/
def values (t : Node) : Finset (List Int) :=
  (if t.is_end then {[]} else ∅) ∪
    (enumerate t.children).attach.foldr (fun p acc =>
      match hc : p.val.2 with
      | some child => acc ∪ (values child).image (fun s => (p.val.1 : Int) :: s)
      | none => acc) ∅
termination_by sizeOf t
decreasing_by exact child_smaller t p.val p.property child hc

/-- Check fixed array lengths and recursive pruning. -/
def valid (t : Node) : Bool :=
  decide (t.children.length = 256) && t.children.attach.all (fun c =>
    match hc : c.val with
    | some child => valid child && !is_empty_node child
    | none => true)
termination_by sizeOf t
decreasing_by
  have hm := c.property
  rw [hc] at hm
  have hs := List.sizeOf_lt_of_mem hm
  cases t
  simp_all [Node.children]
  omega

/-- Forget attached membership evidence in the finite view traversal. -/
theorem values_unfold (t : Node) : values t =
    (if t.is_end then {[]} else ∅) ∪
      (enumerate t.children).foldr (fun p acc => match p.2 with
        | some child => acc ∪ (values child).image (fun s => (p.1 : Int) :: s)
        | none => acc) ∅ := by
  rw [values]
  congr 1
  trans (enumerate t.children).attach.foldr (fun p acc => match p.val.2 with
    | some child => acc ∪ (values child).image (fun s => (p.val.1 : Int) :: s)
    | none => acc) (∅ : Finset (List Int))
  · congr 1
    funext p acc
    cases hc : p.val.2 <;> simp only [hc]
  · exact @List.foldr_attach (Nat × Option Node) (Finset (List Int))
      (enumerate t.children) (fun p acc => match p.2 with
        | some child => acc ∪ (values child).image (fun s => (p.1 : Int) :: s)
        | none => acc) ∅

/-- Finite unions and images agree with their set counterparts along a child list. -/
theorem fold_view (l : List (Nat × Option Node))
    (ih : ∀ p ∈ l, ∀ child, p.2 = some child →
      (↑(values child) : Set (List Int)) = view child) :
    (↑(l.foldr (fun p acc => match p.2 with
      | some child => acc ∪ (values child).image (fun s => (p.1 : Int) :: s)
      | none => acc) (∅ : Finset (List Int))) : Set (List Int)) =
    l.foldr (fun p acc => match p.2 with
      | some child => acc ∪ (view child).image (fun s => (p.1 : Int) :: s)
      | none => acc) ∅ := by
  induction l with
  | nil => simp
  | cons p ps tail =>
    simp only [List.foldr_cons]
    cases hc : p.2 with
    | none => exact tail (fun q hq => ih q (by simp [hq]))
    | some child =>
      simp only [Finset.coe_union, Finset.coe_image]
      rw [tail (fun q hq => ih q (by simp [hq])), ih p (by simp) child hc]

/-- The computed finite key set is exactly the unchanged original view. -/
theorem values_view (t : Node) : (↑(values t) : Set (List Int)) = view t := by
  rw [values_unfold, view_unfold]
  simp only [Finset.coe_union]
  congr 1
  · split <;> simp
  · exact fold_view (enumerate t.children) (fun p hp child hc => values_view child)
termination_by sizeOf t
decreasing_by exact child_smaller t p hp child hc

/-- The executable shape and pruning check agrees with the original predicate. -/
theorem valid_equiv (t : Node) : valid t = true ↔ well_formed t := by
  cases t with
  | mk b cs =>
    rw [valid, well_formed]
    dsimp only [Node.children]
    simp only [Bool.and_eq_true, List.all_eq_true,
      List.mem_attach, true_implies, Subtype.forall]
    apply and_congr (Iff.of_eq (@decide_eq_true_eq (cs.length = 256) _))
    apply forall_congr'
    intro c
    apply forall_congr'
    intro hc
    cases c with
    | none => simp
    | some child => simp only [Bool.and_eq_true, valid_equiv child]
termination_by sizeOf t
decreasing_by
  have hs := List.sizeOf_lt_of_mem hc
  simp_all
  omega

/-- Decide optional input validity, pruning, and every key-byte bound. -/
def pre (t : Option Node) (key : List Int) : Prop :=
  (match t with
    | some n => valid n = true ∧ !is_empty_node n
    | none => True) ∧ ∀ k ∈ key, 0 ≤ k ∧ k < 256

/-- Supply the finite decision for the input predicate. -/
instance preDecidable (t : Option Node) (key : List Int) : Decidable (pre t key) := by
  unfold pre
  cases t <;> infer_instance

/-- Compute the empty view for an absent input tree. -/
def optValues (t : Option Node) : Finset (List Int) :=
  match t with
  | some n => values n
  | none => ∅

/-- Decide candidate validity, nonemptiness, and exact key insertion. -/
def post (t : Option Node) (key : List Int) (result : Node) : Prop :=
  valid result = true ∧ !is_empty_node result ∧ values result = optValues t ∪ {key}

/-- Supply the finite decision for the candidate predicate. -/
instance postDecidable (t : Option Node) (key : List Int) (result : Node) :
    Decidable (post t key result) := by unfold post; infer_instance

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : Option Node) (key : List Int) : pre t key ↔ insert_precond t key := by
  cases t <;> simp [pre, insert_precond, is_valid_key, valid_equiv]

/-- The finite postcondition is equivalent for every candidate and admitted input. -/
theorem post_equiv (t : Option Node) (key : List Int) (result : Node)
    (h : insert_precond t key) : post t key result ↔ insert_postcond t key result h := by
  have hv : (↑(optValues t) : Set (List Int)) = view_opt t := by
    cases t <;> simp [optValues, view_opt, values_view]
  simp only [post, insert_postcond, valid_equiv]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro he
    have := congrArg (fun s : Finset (List Int) => (↑s : Set (List Int))) he
    simpa only [Finset.coe_union, Finset.coe_singleton, values_view, hv] using this
  · intro he
    apply Finset.coe_injective
    simpa only [Finset.coe_union, Finset.coe_singleton, values_view, hv] using he

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an optional trie, preserving all child-list lengths and terminal bits. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "trie exceeds its encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, .arr fields => do
    if fields.size != 3 then throw "expected a terminal bit, extent, and indexed children"
    let terminal ← fields[0]!.getBool?
    let extent ← integer fields[1]!
    if extent < 0 then throw "negative child-list extent"
    let children ← fields[2]!.getArr?
    let mut decoded : List (Option Node) := List.replicate extent.toNat none
    let mut seen : List Nat := []
    for entry in children do
      let pair ← entry.getArr?
      if pair.size != 2 then throw "expected an index and a subtree"
      let index ← integer pair[0]!
      if index < 0 || index ≥ extent then throw "child index outside list"
      if seen.contains index.toNat then throw "duplicate child index"
      let child ← tree fuel pair[1]!
      if child.isNone then throw "expected a present indexed child"
      decoded := decoded.set index.toNat child
      seen := index.toNat :: seen
    pure (some (.mk terminal decoded))
  | _ + 1, _ => throw "expected null or a trie node"

/-- Decode and decide one input and supplied candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let bytes ← (← input.getObjVal? "key").getArr?
  let key ← bytes.toList.mapM integer
  let result ← tree (candidate.compress.length + 1) candidate
  let some result := result | throw "expected a present output node"
  let accepted := decide (pre t key)
  pure (verdict id accepted (if accepted then some (decide (post t key result)) else none))

end DiffTest

/-- Interpret trie candidates with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
