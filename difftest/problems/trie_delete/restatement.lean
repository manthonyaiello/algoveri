/-! Executable predicates for finite byte tries. -/

namespace DiffTest

#print Node.mk.sizeOf_spec
#print instSizeOfNode

/-- Every member contributes strictly less size than its containing list. -/
theorem member_size {α : Type} [SizeOf α] (a : α) (xs : List α) (h : a ∈ xs) :
    sizeOf a < sizeOf xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    change sizeOf a < 1 + sizeOf x + sizeOf xs
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm; omega

/-- A present child is smaller than its containing trie node. -/
theorem child_size (t child : Node) (h : some child ∈ t.children) :
    sizeOf child < sizeOf t := by
  cases t with
  | mk b cs =>
    have hm := member_size (some child) cs h
    change 1 + sizeOf child < sizeOf cs at hm
    simp only [Node.mk.sizeOf_spec]
    trace_state
    omega

/-- An enumerated slot's child belongs to the original child list. -/
theorem enumerated_child (t : Node) (ic : Nat × Option Node)
    (h : ic ∈ enumerate t.children) : ic.2 ∈ t.children :=
  (List.of_mem_zip h).2

/-- Decide recursive shape and eager pruning of every child. -/
def wf (t : Node) : Bool :=
  match t with
  | .mk _ children => decide (children.length = 256) && children.attach.all (fun c =>
      match hc : c.val with
      | none => true
      | some child => wf child && !is_empty_node child)
termination_by sizeOf t
decreasing_by
  apply child_size
  simpa only [Node.children, hc] using c.property

/-- The recursive decision retains the original pruning predicate. -/
theorem wf_equiv (t : Node) : wf t = true ↔ well_formed t := by
  cases t with
  | mk b children =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, well_formed,
      List.mem_attach, forall_const, Subtype.forall]
    apply and_congr Iff.rfl
    apply forall_congr'
    intro c
    apply imp_congr_right
    intro hc
    cases c with
    | none => simp
    | some child => simp only [Bool.and_eq_true, wf_equiv child]
termination_by sizeOf t
decreasing_by
  apply child_size
  assumption

/-- Enumerate the finite set of keys by prefixing each present child view. -/
def keys (t : Node) : Finset (List Int) :=
  let current := if t.is_end then {[]} else ∅
  let children := (enumerate t.children).attach.foldr (fun ic acc =>
    match hc : ic.val.2 with
    | some child => acc ∪ (keys child).image (fun suffix => (ic.val.1 : Int) :: suffix)
    | none => acc) ∅
  current ∪ children
termination_by sizeOf t
decreasing_by
  apply child_size
  rw [← hc]
  exact enumerated_child t ic.val ic.property

/-- Finite key enumeration has exactly the original set membership. -/
theorem keys_equiv (t : Node) : (↑(keys t) : Set (List Int)) = view t := by
  rw [keys, view]
  simp only [Finset.coe_union]
  congr 1
  · split <;> simp
  · have h (ic : Nat × Option Node) (hm : ic ∈ enumerate t.children) :
        (↑(match ic.2 with
          | some child => (keys child).image (fun suffix => (ic.1 : Int) :: suffix)
          | none => ∅) : Set (List Int)) =
        (match ic.2 with
          | some child => (view child).image (fun suffix => (ic.1 : Int) :: suffix)
          | none => ∅) := by
      cases hc : ic.2 with
      | none => simp
      | some child => simp only [Finset.coe_image, keys_equiv child]
    generalize he : enumerate t.children = cs at *
    clear he
    induction cs with
    | nil => simp
    | cons ic rest ih =>
      simp only [List.attach_cons, List.foldr_cons, List.foldr_map]
      cases hc : ic.2 with
      | none => simp_all
      | some child => simp_all [Finset.coe_union, Finset.coe_image]
termination_by sizeOf t
decreasing_by
  apply child_size
  rw [← hc]
  exact enumerated_child t ic hm

/-- Decide optional root validity, including pruning the root itself. -/
def valid : Option Node → Prop
  | none => True
  | some t => wf t = true ∧ !is_empty_node t

/-- Decide optional root validity by inspecting its constructor. -/
instance validDecidable (t : Option Node) : Decidable (valid t) := by
  cases t <;> unfold valid <;> infer_instance

/-- Optional validity equals the original root predicate. -/
theorem valid_equiv (t : Option Node) : valid t ↔
    (match t with | none => True | some n => well_formed n ∧ !is_empty_node n) := by
  cases t <;> simp [valid, wf_equiv]

/-- Collect the finite view of an optional root. -/
def optKeys : Option Node → Finset (List Int)
  | none => ∅
  | some t => keys t

/-- The optional finite view equals its original set counterpart. -/
theorem optKeys_equiv (t : Option Node) : (↑(optKeys t) : Set (List Int)) = view_opt t := by
  cases t <;> simp [optKeys, view_opt, keys_equiv]

/-- Decide the input root invariant and byte membership of the key. -/
def pre (t : Option Node) (key : List Int) : Prop :=
  valid t ∧ key.all (fun k => decide (0 ≤ k ∧ k < 256)) = true

/-- Decide the finite input predicate. -/
instance preDecidable (t : Option Node) (key : List Int) : Decidable (pre t key) :=
  inferInstanceAs (Decidable (valid t ∧ key.all (fun k => decide (0 ≤ k ∧ k < 256)) = true))

/-- Preserve the original match grouping when deciding candidate acceptance. -/
def post (t : Option Node) (key : List Int) (result : Option Node) : Prop :=
  match result with
  | some res => valid (some res)
  | none => True ∧ optKeys result = (optKeys t).erase key

/-- Decide the finite output predicate. -/
instance postDecidable (t : Option Node) (key : List Int) (result : Option Node) :
    Decidable (post t key result) := by
  cases result <;> unfold post <;> infer_instance

/-- The finite precondition equals the unchanged original proposition. -/
theorem pre_equiv (t : Option Node) (key : List Int) : pre t key ↔ delete_precond t key := by
  simp only [pre, delete_precond, valid_equiv, is_valid_key, List.all_eq_true,
    decide_eq_true_eq]
  cases t <;> rfl

/-- The finite postcondition equals the original for every valid input. -/
theorem post_equiv (t : Option Node) (key : List Int) (result : Option Node)
    (h : delete_precond t key) : post t key result ↔ delete_postcond t key result h := by
  cases result with
  | some res => exact valid_equiv (some res)
  | none =>
    simp only [post, delete_postcond, true_and]
    constructor
    · intro he
      have := congrArg (fun s : Finset (List Int) => (↑s : Set (List Int))) he
      simpa [optKeys_equiv] using this
    · intro he
      apply Finset.coe_injective
      simpa [optKeys_equiv] using he

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode sparse child slots while preserving the original list length. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "tree exceeds encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, j => do
    let fields ← j.getArr?
    if fields.size != 3 then throw "expected terminal, length and children"
    let terminal ← fields[0]!.getBool?
    let count ← natural fields[1]!
    let entries ← fields[2]!.getArr?
    let mut slots : List (Nat × Option Node) := []
    for entry in entries do
      let pair ← entry.getArr?
      if pair.size != 2 then throw "expected child slot and subtree"
      let index ← natural pair[0]!
      if index ≥ count || (slots.any (fun p => p.1 == index)) then throw "invalid child slot"
      let child ← tree fuel pair[1]!
      slots := slots ++ [(index, child)]
    pure (some (.mk terminal ((List.range count).map (fun i =>
      (slots.find? (fun p => p.1 == i)).bind Prod.snd))))

/-- Decode and judge one optional-trie deletion candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let result ← tree (candidate.compress.length + 1) candidate
  let key ← (← (← input.getObjVal? "key").getArr?).toList.mapM integer
  let accepted := decide (pre t key)
  pure (verdict id accepted (if accepted then some (decide (post t key result)) else none))

end DiffTest

/-- Interpret deletion contracts with the shared case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase

#print axioms DiffTest.valid_equiv
#eval (Lean.Json.parse "{\"id\": \"smoke-accept\", \"input\": {\"tree\": [true, \"256\", [[\"0\", [true, \"256\", []]]]], \"key\": [\"0\"]}, \"candidate\": [true, \"256\", []]}").bind DiffTest.judgeCase
#eval (Lean.Json.parse "{\"id\": \"smoke-post\", \"input\": {\"tree\": [true, \"256\", [[\"0\", [true, \"256\", []]]]], \"key\": [\"0\"]}, \"candidate\": [false, \"256\", []]}").bind DiffTest.judgeCase
#eval (Lean.Json.parse "{\"id\": \"smoke-pre\", \"input\": {\"tree\": [false, \"256\", []], \"key\": []}, \"candidate\": [true, \"256\", []]}").bind DiffTest.judgeCase
#eval (Lean.Json.parse "{\"id\": \"smoke-malformed\", \"input\": {\"tree\": [true, \"256\", [[\"0\", [true, \"256\", []]]]], \"key\": [\"0\"]}, \"candidate\": [\"invalid\"]}").bind DiffTest.judgeCase
#eval (Lean.Json.parse "{\"id\": \"smoke-after-malformed\", \"input\": {\"tree\": [true, \"256\", [[\"0\", [true, \"256\", []]]]], \"key\": [\"0\"]}, \"candidate\": [true, \"256\", []]}").bind DiffTest.judgeCase
#eval (Lean.Json.parse "{\"id\": \"smoke-ambient\", \"input\": {\"tree\": [true, \"256\", [[\"0\", [true, \"256\", []]]]], \"key\": [\"0\"]}, \"candidate\": [true, \"256\", []]}").bind DiffTest.judgeCase
