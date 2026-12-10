/-! Finite decisions for ternary search tree insertion. -/

namespace DiffTest

/-- A present child is smaller than its enclosing optional value. -/
theorem child_size (c : Node) (o : Option Node) (h : c ∈ o) : sizeOf c < sizeOf o := by
  cases o <;> simp_all

/-- Enumerate the finite set of represented keys. -/
def keys : Node → Finset (List Int)
  | .mk v b l m r =>
    (match l with | some c => keys c | none => ∅) ∪
    (match r with | some c => keys c | none => ∅) ∪
    (match m with | some c => (keys c).image (v :: ·) | none => ∅) ∪
    (if b then {[v]} else ∅)

/-- Finite enumeration agrees with the original set view. -/
theorem keys_membership (t : Node) (s : List Int) : s ∈ keys t ↔ s ∈ view t := by
  induction t using (measure (sizeOf : Node → Nat)).wf.induction generalizing s with
  | _ t ih =>
    cases t with
    | mk v b l m r =>
      have hl (c : Node) (hc : c ∈ l) := ih c (by
        have := child_size c l hc
        change sizeOf c < sizeOf (Node.mk v b l m r)
        simp; omega)
      have hm (c : Node) (hc : c ∈ m) := ih c (by
        have := child_size c m hc
        change sizeOf c < sizeOf (Node.mk v b l m r)
        simp; omega)
      have hr (c : Node) (hc : c ∈ r) := ih c (by
        have := child_size c r hc
        change sizeOf c < sizeOf (Node.mk v b l m r)
        simp; omega)
      rw [keys.eq_def, view]
      simp only [Node.left, Node.right, Node.mid, Node.val, Node.is_end]
      cases l <;> cases m <;> cases r <;> cases b <;>
        simp at hl hm hr <;>
        simp [hl, hm, hr, Finset.mem_image, Set.mem_image, or_assoc]

/-- Decide a strict head comparison, rejecting empty keys. -/
def headOrdered (v : Int) (less : Bool) : List Int → Bool
  | [] => false
  | x :: _ => if less then decide (x < v) else decide (x > v)

/-- The executable head comparison agrees with the original key pattern. -/
theorem headOrdered_equiv (v : Int) (less : Bool) (s : List Int) :
    headOrdered v less s = true ↔
      (match s with | [] => False | x :: _ => if less then x < v else x > v) := by
  cases s <;> cases less <;> simp [headOrdered]

/-- Decide recursive validity, pruning and ordering over finite key views. -/
def valid : Node → Bool
  | .mk v _ l m r =>
    decide (0 ≤ v ∧ v < 256) &&
    (match l with
     | none => true
     | some c => valid c && !is_empty_node c &&
         decide (∀ s ∈ keys c, headOrdered v true s = true)) &&
    (match r with
     | none => true
     | some c => valid c && !is_empty_node c &&
         decide (∀ s ∈ keys c, headOrdered v false s = true)) &&
    (match m with | none => true | some c => valid c && !is_empty_node c)

/-- Executable validity is equivalent to the original recursive predicate. -/
theorem valid_equiv (t : Node) : valid t = true ↔ well_formed t := by
  induction t using (measure (sizeOf : Node → Nat)).wf.induction with
  | _ t ih =>
    cases t with
    | mk v b l m r =>
      have hl (c : Node) (hc : c ∈ l) := ih c (by
        have := child_size c l hc
        change sizeOf c < sizeOf (Node.mk v b l m r)
        simp; omega)
      have hm (c : Node) (hc : c ∈ m) := ih c (by
        have := child_size c m hc
        change sizeOf c < sizeOf (Node.mk v b l m r)
        simp; omega)
      have hr (c : Node) (hc : c ∈ r) := ih c (by
        have := child_size c r hc
        change sizeOf c < sizeOf (Node.mk v b l m r)
        simp; omega)
      rw [valid.eq_def, well_formed]
      simp only [Node.left, Node.right, Node.mid, Node.val]
      cases l <;> cases m <;> cases r <;>
        simp at hl hm hr <;>
        simp [Bool.and_eq_true, hl, hm, hr, headOrdered_equiv, keys_membership, and_assoc]

/-- Enumerate the keys of an optional input tree. -/
def optionalKeys (t : Option Node) : Finset (List Int) :=
  match t with | none => ∅ | some c => keys c

/-- Decide validity, byte-valued key membership and nonempty insertion keys. -/
def pre (t : Option Node) (key : List Int) : Prop :=
  (match t with | none => true | some c => valid c && !is_empty_node c) = true ∧
  (∀ k ∈ key, 0 ≤ k ∧ k < 256) ∧ key.length > 0

/-- Supply a finite decision for the input predicate. -/
instance preDecidable (t : Option Node) (key : List Int) : Decidable (pre t key) :=
  inferInstanceAs (Decidable (_ = true ∧ (∀ k ∈ key, 0 ≤ k ∧ k < 256) ∧ key.length > 0))

/-- Decide validity, pruning and exact key-set insertion for a candidate. -/
def post (t : Option Node) (key : List Int) (result : Node) : Prop :=
  valid result = true ∧ !is_empty_node result = true ∧
    keys result = optionalKeys t ∪ {key}

/-- Supply a finite decision for the output predicate. -/
instance postDecidable (t : Option Node) (key : List Int) (result : Node) :
    Decidable (post t key result) :=
  inferInstanceAs (Decidable (valid result = true ∧ !is_empty_node result = true ∧
    keys result = optionalKeys t ∪ {key}))

/-- The finite input predicate restates the unchanged original. -/
theorem pre_equiv (t : Option Node) (key : List Int) : pre t key ↔ insert_precond t key := by
  cases t <;> simp [pre, insert_precond, is_valid_key, valid_equiv]

/-- The finite output predicate restates the unchanged original under its precondition. -/
theorem post_equiv (t : Option Node) (key : List Int) (result : Node)
    (h : insert_precond t key) : post t key result ↔ insert_postcond t key result h := by
  have memopt (s : List Int) : s ∈ optionalKeys t ↔ s ∈ view_opt t := by
    cases t <;> simp [optionalKeys, view_opt, keys_membership]
  simp only [post, insert_postcond, valid_equiv]
  constructor
  · rintro ⟨hv, hn, hk⟩
    refine ⟨hv, hn, Set.ext (fun s => ?_)⟩
    have hs := Finset.ext_iff.mp hk s
    simpa only [Finset.mem_union, Finset.mem_singleton, keys_membership,
      memopt, Set.mem_union, Set.mem_singleton_iff] using hs
  · rintro ⟨hv, hn, hk⟩
    refine ⟨hv, hn, Finset.ext (fun s => ?_)⟩
    have hs := Set.ext_iff.mp hk s
    simpa only [Finset.mem_union, Finset.mem_singleton, keys_membership,
      memopt, Set.mem_union, Set.mem_singleton_iff] using hs

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode an optional tree with fuel derived from its serialized size. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "tree exceeds its encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, .arr fields => do
    if fields.size != 5 then throw "expected five node fields"
    let v ← integer fields[0]!
    let b ← fields[1]!.getBool?
    let l ← tree fuel fields[2]!
    let m ← tree fuel fields[3]!
    let r ← tree fuel fields[4]!
    pure (some (.mk v b l m r))
  | _ + 1, _ => throw "expected null or a tree node"

/-- Decode a key, input tree and present candidate, then decide both contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let candidate ← j.getObjVal? "candidate"
  let t ← tree (initial.compress.length + 1) initial
  let key ← ((← (← input.getObjVal? "key").getArr?).toList.mapM integer)
  let some result ← tree (candidate.compress.length + 1) candidate
    | throw "candidate must be a present node"
  let accepted := decide (pre t key)
  pure (verdict id accepted (if accepted then some (decide (post t key result)) else none))

end DiffTest

/-- Interpret each candidate inside the shared case exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
