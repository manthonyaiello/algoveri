/-! Executable decisions of byte-trie search contracts. -/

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

/-- Check every present child and the pruning invariant. -/
def validNode (t : Node) : Bool :=
  decide (t.children.length = 256) && t.children.attach.all (fun x =>
    match hx : x.val with
    | none => true
    | some child => validNode child && !is_empty_node child)
termination_by sizeOf t
decreasing_by
  have hm : some child ∈ t.children := hx ▸ x.property
  have h := List.sizeOf_lt_of_mem hm
  cases t
  simp_all [Node.children]
  omega

/-- The finite recursive child check agrees with original well-formedness. -/
theorem validNode_equiv (t : Node) : validNode t = true ↔ well_formed t := by
  cases t with
  | mk b children =>
    rw [validNode, well_formed]
    simp only [Node.children, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hlen, hall⟩
      refine ⟨of_decide_eq_true hlen, ?_⟩
      intro child hm
      have hc := hall ⟨some child, hm⟩ (List.mem_attach _ _)
      simp only [Bool.and_eq_true] at hc
      exact ⟨(validNode_equiv child).mp hc.1, hc.2⟩
    · rintro ⟨hlen, hall⟩
      refine ⟨decide_eq_true hlen, ?_⟩
      intro x _
      cases hx : x.val with
      | none => simp
      | some child =>
        have hc := hall child (hx ▸ x.property)
        simpa only [Bool.and_eq_true] using And.intro ((validNode_equiv child).mpr hc.1) hc.2
termination_by sizeOf t
decreasing_by
  all_goals
    have hm : some child ∈ children := by
      first | assumption | simpa only [hx] using x.property
    have h := List.sizeOf_lt_of_mem hm
    simp_all
    omega

/-- Follow the finite enumerated children for a single candidate key. -/
def member (t : Node) : List Int → Bool
  | [] => t.is_end
  | c :: cs => (enumerate t.children).any (fun p =>
      match p.2 with
      | none => false
      | some child => decide ((p.1 : Int) = c) && member child cs)

/-- Expand membership in the original finite child union. -/
theorem fold_member (ps : List (Nat × Option Node)) (key : List Int) :
    key ∈ ps.foldr (fun p acc => match p.2 with
      | some child => acc ∪ (view child).image (fun s => (p.1 : Int) :: s)
      | none => acc) (∅ : Set (List Int)) ↔
    ∃ p ∈ ps, ∃ child, p.2 = some child ∧
      ∃ suffix ∈ view child, (p.1 : Int) :: suffix = key := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases hp : p.2 <;> simp [List.foldr, hp, ih, Set.mem_image, or_comm]

/-- Key-directed finite membership agrees with the original set view. -/
theorem member_equiv (key : List Int) (t : Node) :
    member t key = true ↔ key ∈ view t := by
  induction key generalizing t with
  | nil =>
    rw [view_unfold]
    simp [member, fold_member]
  | cons c cs ih =>
    rw [view_unfold]
    simp only [member, List.any_eq_true, Set.mem_union, fold_member]
    have hempty : (c :: cs) ∉ (if t.is_end then ({[]} : Set (List Int)) else ∅) := by
      split <;> simp
    simp only [hempty, false_or]
    constructor
    · rintro ⟨p, hp, h⟩
      cases hc : p.2 with
      | none => simp [hc] at h
      | some child =>
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨p, hp, child, hc, cs, (ih child).mp h.2, by simp [h.1]⟩
    · rintro ⟨p, hp, child, hc, suffix, hs, heq⟩
      have he := List.cons.inj heq
      refine ⟨p, hp, ?_⟩
      simp only [hc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨he.1, (ih child).mpr (he.2 ▸ hs)⟩

/-- Decide structural validity, root pruning, and the key-byte constraint. -/
def pre (t : Option Node) (key : List Int) : Prop :=
  (match t with
   | none => True
   | some node => validNode node = true ∧ !is_empty_node node) ∧
  ∀ k ∈ key, 0 ≤ k ∧ k < 256

/-- Compute the finite precondition. -/
instance preDecidable (t : Option Node) (key : List Int) : Decidable (pre t key) := by
  unfold pre
  cases t <;> infer_instance

/-- Decide whether the candidate equals finite key membership. -/
def post (t : Option Node) (key : List Int) (result : Bool) : Prop :=
  result = (match t with | none => false | some node => member node key)

/-- Compute the finite postcondition. -/
instance postDecidable (t : Option Node) (key : List Int) (result : Bool) :
    Decidable (post t key result) := inferInstanceAs (Decidable (_ = _))

/-- The finite input predicate is equivalent to the original. -/
theorem pre_equiv (t : Option Node) (key : List Int) : pre t key ↔ search_precond t key := by
  cases t <;> simp [pre, search_precond, is_valid_key, validNode_equiv]

/-- The finite candidate predicate is equivalent under the original precondition. -/
theorem post_equiv (t : Option Node) (key : List Int) (result : Bool)
    (h : search_precond t key) : post t key result ↔ search_postcond t key result h := by
  cases t with
  | none => simp [post, search_postcond, view_opt]
  | some node =>
    simp only [post, search_postcond, view_opt]
    have hm := member_equiv key node
    cases result <;> cases hv : member node key <;> simp_all

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode all child slots with fuel bounded by serialized input size. -/
def tree : Nat → Lean.Json → Except String (Option Node)
  | 0, _ => throw "trie exceeds encoding size"
  | _ + 1, .null => pure none
  | fuel + 1, j => do
    let fields ← j.getArr?
    if fields.size != 2 then throw "expected terminal marker and child array"
    let terminal ← fields[0]!.getBool?
    let children ← fields[1]!.getArr?
    let decoded ← children.toList.mapM (tree fuel)
    pure (some (.mk terminal decoded))

/-- Decode and judge one immutable trie and Boolean candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let initial ← input.getObjVal? "tree"
  let t ← tree (initial.compress.length + 1) initial
  let key ← (← (← input.getObjVal? "key").getArr?).toList.mapM integer
  let result ← (← j.getObjVal? "candidate").getBool?
  let accepted := decide (pre t key)
  pure (verdict id accepted (if accepted then some (decide (post t key result)) else none))

end DiffTest

/-- Interpret the trie judge with a separate exception boundary per case. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
