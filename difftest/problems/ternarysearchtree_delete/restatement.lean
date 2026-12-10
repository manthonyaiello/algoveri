/-! Finite key views and decisions for ternary search tree deletion. -/

namespace DiffTest

/-- Enumerate the represented keys, retaining prefix images. -/
def values : Node → Finset (List Int)
  | .mk v e l m r =>
    (match l with | none => ∅ | some c => values c) ∪
    (match r with | none => ∅ | some c => values c) ∪
    (match m with | none => ∅ | some c => (values c).image (v :: ·)) ∪
    (if e then {[v]} else ∅)
termination_by t => sizeOf t

/-- Finite key membership equals membership in the original set view. -/
theorem values_membership (t : Node) (s : List Int) :
    s ∈ values t ↔ s ∈ view t := by
  cases t with
  | mk v e l m r =>
    have hl : ∀ (s : List Int), s ∈ (match l with | none => (∅ : Finset (List Int)) | some c => values c) ↔
        s ∈ (match l with | none => (∅ : Set (List Int)) | some c => view c) := by
      cases l with
      | none => simp
      | some c => exact values_membership c
    have hm : ∀ (s : List Int), s ∈ (match m with | none => (∅ : Finset (List Int)) | some c => values c) ↔
        s ∈ (match m with | none => (∅ : Set (List Int)) | some c => view c) := by
      cases m with
      | none => simp
      | some c => exact values_membership c
    have hr : ∀ (s : List Int), s ∈ (match r with | none => (∅ : Finset (List Int)) | some c => values c) ↔
        s ∈ (match r with | none => (∅ : Set (List Int)) | some c => view c) := by
      cases r with
      | none => simp
      | some c => exact values_membership c
    rw [values.eq_def, view.eq_def]
    cases l <;> cases m <;> cases r <;>
      simp_all [Node.left, Node.mid, Node.right, Node.val, Node.is_end,
        Finset.mem_image, Set.mem_image]
termination_by sizeOf t
decreasing_by all_goals simp_all; omega

/-- Decide strict comparison with the first character, rejecting an empty key. -/
def headLess (s : List Int) (v : Int) : Bool :=
  match s with | [] => false | h :: _ => decide (h < v)

/-- First-character comparison agrees with the original list match. -/
theorem headLess_equiv (s : List Int) (v : Int) : headLess s v = true ↔
    (match s with | [] => False | h :: _ => h < v) := by
  cases s <;> simp [headLess]

/-- Decide reverse comparison with the first character, rejecting an empty key. -/
def headGreater (s : List Int) (v : Int) : Bool :=
  match s with | [] => false | h :: _ => decide (h > v)

/-- Reverse first-character comparison agrees with the original list match. -/
theorem headGreater_equiv (s : List Int) (v : Int) : headGreater s v = true ↔
    (match s with | [] => False | h :: _ => h > v) := by
  cases s <;> simp [headGreater]

/-- Decide byte ranges, recursive pruning, and ordering of represented first characters. -/
def valid : Node → Bool
  | .mk v e l m r =>
    decide (0 ≤ v ∧ v < 256) &&
    (match l with
     | none => true
     | some c => valid c && !is_empty_node c &&
         decide (∀ s ∈ values c, headLess s v = true)) &&
    (match r with
     | none => true
     | some c => valid c && !is_empty_node c &&
         decide (∀ s ∈ values c, headGreater s v = true)) &&
    (match m with | none => true | some c => valid c && !is_empty_node c)
termination_by t => sizeOf t

/-- Finite validity agrees with the unchanged recursive predicate. -/
theorem valid_equiv (t : Node) : valid t = true ↔ well_formed t := by
  cases t with
  | mk v e l m r =>
    have hl : ∀ c ∈ l, valid c = true ↔ well_formed c := by
      cases l with
      | none => simp
      | some c => simp only [Option.mem_some_iff]; intro d hd; subst d; exact valid_equiv c
    have hm : ∀ c ∈ m, valid c = true ↔ well_formed c := by
      cases m with
      | none => simp
      | some c => simp only [Option.mem_some_iff]; intro d hd; subst d; exact valid_equiv c
    have hr : ∀ c ∈ r, valid c = true ↔ well_formed c := by
      cases r with
      | none => simp
      | some c => simp only [Option.mem_some_iff]; intro d hd; subst d; exact valid_equiv c
    rw [valid.eq_def, well_formed.eq_def]
    cases l <;> cases m <;> cases r <;>
      simp_all only [Node.left, Node.mid, Node.right, Node.val,
        Bool.and_eq_true, decide_eq_true_eq, values_membership,
        headLess_equiv, headGreater_equiv, Option.mem_some_iff,
        forall_eq, and_assoc, Bool.true_eq, true_and, and_true]
termination_by sizeOf t
decreasing_by all_goals simp_all; omega

/-- Decide validity and nonemptiness for an optional tree. -/
def optionalValid : Option Node → Bool
  | none => true
  | some c => valid c && !is_empty_node c

/-- Enumerate keys of an optional tree. -/
def optionalValues : Option Node → Finset (List Int)
  | none => ∅
  | some c => values c

/-- Optional finite validity agrees with the original optional predicate. -/
theorem optionalValid_equiv (t : Option Node) : optionalValid t = true ↔
    (match t with | some c => well_formed c ∧ !is_empty_node c | none => True) := by
  cases t <;> simp [optionalValid, valid_equiv]

/-- Optional key membership agrees with the original wrapper. -/
theorem optionalValues_membership (t : Option Node) (s : List Int) :
    s ∈ optionalValues t ↔ s ∈ view_opt t := by
  cases t <;> simp [optionalValues, view_opt, values_membership]

/-- Decide input validity and each deletion-key byte bound. -/
def pre (t : Option Node) (key : List Int) : Prop :=
  optionalValid t = true ∧ ∀ k ∈ key, 0 ≤ k ∧ k < 256

/-- Supply the executable precondition decision. -/
instance preDecidable (t : Option Node) (key : List Int) : Decidable (pre t key) :=
  inferInstanceAs (Decidable (optionalValid t = true ∧ ∀ k ∈ key, 0 ≤ k ∧ k < 256))

/-- Decide candidate validity and exact deletion membership. -/
def post (t : Option Node) (key : List Int) (result : Option Node) : Prop :=
  optionalValid result = true ∧ optionalValues result = (optionalValues t).erase key

/-- Supply the executable postcondition decision. -/
instance postDecidable (t : Option Node) (key : List Int) (result : Option Node) :
    Decidable (post t key result) :=
  inferInstanceAs (Decidable (optionalValid result = true ∧
    optionalValues result = (optionalValues t).erase key))

/-- The finite input predicate is equivalent to the original precondition. -/
theorem pre_equiv (t : Option Node) (key : List Int) : pre t key ↔ delete_precond t key := by
  simp only [pre, delete_precond, optionalValid_equiv, is_valid_key]

/-- The finite output predicate is equivalent for every candidate under the original input. -/
theorem post_equiv (t : Option Node) (key : List Int) (result : Option Node)
    (h : delete_precond t key) : post t key result ↔ delete_postcond t key result h := by
  simp only [post, delete_postcond, optionalValid_equiv]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hv
    apply Set.ext
    intro s
    have hs := Finset.ext_iff.mp hv s
    simpa only [Finset.mem_erase, optionalValues_membership, Set.mem_diff,
      Set.mem_singleton_iff, and_comm] using hs
  · intro hv
    apply Finset.ext
    intro s
    have hs := Set.ext_iff.mp hv s
    simpa only [Finset.mem_erase, optionalValues_membership, Set.mem_diff,
      Set.mem_singleton_iff, and_comm] using hs

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an owned optional node using its serialized length as fuel. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, .arr fields => do
    if fields.size != 5 then throw "expected a five-field tree node"
    let v ← integer fields[0]!
    let e ← fields[1]!.getBool?
    let l ← tree fuel fields[2]!
    let m ← tree fuel fields[3]!
    let r ← tree fuel fields[4]!
    pure (some (.mk v e l m r))
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode and judge one deletion candidate through the finite predicates. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let output ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let result ← tree (output.compress.length + 1) output
  let key ← (← (← input.getObjVal? "key").getArr?).toList.mapM integer
  let accepted := decide (pre t key)
  pure (verdict id accepted (if accepted then some (decide (post t key result)) else none))

end DiffTest

/-- Interpret the deletion judge with a separate exception boundary per candidate. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
