/-! Finite decisions for the unchanged ternary search tree contracts. -/

namespace DiffTest

/-- Enumerate represented keys, retaining each middle-edge prefix. -/
def keys (t : Node) : Finset (List Int) :=
  match t with
  | .mk v b l m r =>
    (match l with | some c => keys c | none => ∅) ∪
    (match r with | some c => keys c | none => ∅) ∪
    (match m with | some c => (keys c).image (v :: ·) | none => ∅) ∪
    (if b then {[v]} else ∅)

/-- Finite key enumeration equals membership in the original set view. -/
theorem keys_membership (t : Node) (s : List Int) : s ∈ keys t ↔ s ∈ view t := by
  cases t with
  | mk v b l m r =>
    have hl (c : Node) (_hc : l = some c) (s : List Int) := keys_membership c s
    have hm (c : Node) (_hc : m = some c) (s : List Int) := keys_membership c s
    have hr (c : Node) (_hc : r = some c) (s : List Int) := keys_membership c s
    rw [keys.eq_def, view]
    cases l <;> cases m <;> cases r <;> cases b <;>
      simp_all [Node.left, Node.mid, Node.right, Node.val, Node.is_end, or_assoc]
termination_by sizeOf t
decreasing_by all_goals simp_all; omega

/-- Require a nonempty key whose first character satisfies the given relation. -/
def headBound (relation : Int → Int → Prop) (v : Int) (s : List Int) : Prop :=
  match s with | [] => False | x :: _ => relation x v

/-- Decide a first-character relation by inspecting the concrete key. -/
instance headBoundDecidable (relation : Int → Int → Prop) [DecidableRel relation]
    (v : Int) (s : List Int) : Decidable (headBound relation v s) := by
  cases s <;> unfold headBound <;> infer_instance

/-- Reflect the bounded head test into the original set quantifier. -/
theorem head_decide_equiv (t : Node) (relation : Int → Int → Prop)
    [DecidableRel relation] (v : Int) :
    decide (∀ s ∈ keys t, headBound relation v s) = true ↔
      ∀ s ∈ view t, headBound relation v s := by
  rw [decide_eq_true_eq]
  simp only [keys_membership]

/-- Decide recursive validity and pruning with finite child-key checks. -/
def valid (t : Node) : Bool :=
  match t with
  | .mk v _ l m r =>
    decide (0 ≤ v ∧ v < 256) &&
    (match l with
     | some c => valid c && !is_empty_node c &&
       decide (∀ s ∈ keys c, headBound (· < ·) v s)
     | none => true) &&
    (match r with
     | some c => valid c && !is_empty_node c &&
       decide (∀ s ∈ keys c, headBound (· > ·) v s)
     | none => true) &&
    (match m with | some c => valid c && !is_empty_node c | none => true)

/-- Finite validity agrees with the original quantified recursive predicate. -/
theorem valid_equiv (t : Node) : valid t = true ↔ well_formed t := by
  cases t with
  | mk v b l m r =>
    have hl (c : Node) (_hc : l = some c) := valid_equiv c
    have hm (c : Node) (_hc : m = some c) := valid_equiv c
    have hr (c : Node) (_hc : r = some c) := valid_equiv c
    rw [valid.eq_def, well_formed]
    cases l <;> cases m <;> cases r <;>
      simp only [Node.left, Node.mid, Node.right, Node.val, Bool.and_eq_true] <;>
      simp only [head_decide_equiv, decide_eq_true_eq] <;>
      simp_all [headBound, and_assoc]
termination_by sizeOf t
decreasing_by all_goals simp_all; omega

/-- Decide root validity, pruning and the byte range of every key element. -/
def pre (t : Option Node) (key : List Int) : Prop :=
  (match t with | some c => valid c = true ∧ is_empty_node c = false | none => True) ∧
  (∀ k ∈ key, 0 ≤ k ∧ k < 256)

/-- Supply the executable precondition decision. -/
instance preDecidable (t : Option Node) (key : List Int) : Decidable (pre t key) := by
  unfold pre
  cases t <;> infer_instance

/-- Decide exact agreement of the Boolean candidate with finite key membership. -/
def post (t : Option Node) (key : List Int) (result : Bool) : Prop :=
  result = decide (key ∈ (match t with | some c => keys c | none => ∅))

/-- Supply the executable postcondition decision. -/
instance postDecidable (t : Option Node) (key : List Int) (result : Bool) :
    Decidable (post t key result) := inferInstanceAs (Decidable (result = _))

/-- The finite precondition is equivalent to the unchanged original. -/
theorem pre_equiv (t : Option Node) (key : List Int) : pre t key ↔ search_precond t key := by
  cases t <;> simp [pre, search_precond, is_valid_key, valid_equiv]

/-- The finite postcondition is equivalent for every candidate and valid input. -/
theorem post_equiv (t : Option Node) (key : List Int) (result : Bool)
    (h : search_precond t key) : post t key result ↔ search_postcond t key result h := by
  cases t <;> cases result <;>
    simp [post, search_postcond, view_opt, keys_membership]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a shape-preserving ternary tree with fuel from its serialized size. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, .arr fields => do
    if fields.size != 5 then throw "expected a five-field tree node"
    let v ← integer fields[0]!
    let b ← fields[1]!.getBool?
    let l ← tree fuel fields[2]!
    let m ← tree fuel fields[3]!
    let r ← tree fuel fields[4]!
    pure (some (.mk v b l m r))
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode and decide one concrete input and Boolean candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let raw ← input.getObjVal? "tree"
  let t ← tree (raw.compress.length + 1) raw
  let key ← (← (← input.getObjVal? "key").getArr?).toList.mapM integer
  let result ← (← j.getObjVal? "candidate").getBool?
  let accepted := decide (pre t key)
  pure (verdict id accepted (if accepted then some (decide (post t key result)) else none))

end DiffTest

/-- Interpret independent JSON-lines contract decisions. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
