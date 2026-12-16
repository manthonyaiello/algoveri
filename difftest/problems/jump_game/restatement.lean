/-! Finite path enumeration for the original jump-game contracts. -/

namespace DiffTest

/-- Decide the input bounds using finite indices. -/
def pre (nums : List Nat) : Prop :=
  0 < nums.length ∧ nums.length ≤ 10000 ∧
    ∀ i : Fin nums.length, nums.getD i 0 ≤ 10000

/-- Compute the bounded input predicate. -/
instance preDecidable (nums : List Nat) : Decidable (pre nums) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ _ : Fin nums.length, _))

/-- Decide all endpoint, vertex and adjacent-edge conditions. -/
def valid (path nums : List Nat) : Prop :=
  path.length > 0 ∧ path.head? = some 0 ∧
    path.getLast? = some (nums.length - 1) ∧
    (∀ i : Fin path.length, path.getD i 0 < nums.length) ∧
    (∀ i : Fin (path.length - 1),
      path.getD i 0 < path.getD (i + 1) 0 ∧
      path.getD (i + 1) 0 ≤ path.getD i 0 + nums.getD (path.getD i 0) 0)

/-- Compute the finite path predicate. -/
instance validDecidable (path nums : List Nat) : Decidable (valid path nums) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (∀ _ : Fin path.length, _) ∧
    (∀ _ : Fin (path.length - 1), _)))

/-- Finite indices preserve the original path predicate. -/
theorem valid_equiv (path nums : List Nat) :
    valid path nums ↔ is_valid_jump_path path nums := by
  constructor
  · rintro ⟨hn, hh, ht, hv, he⟩
    exact ⟨hn, hh, ht, fun i hi => hv ⟨i, hi⟩, fun i hi => he ⟨i, hi⟩⟩
  · rintro ⟨hn, hh, ht, hv, he⟩
    exact ⟨hn, hh, ht, fun i => hv i i.isLt, fun i => he i i.isLt⟩

/-- Strict adjacent steps imply pairwise strict ordering. -/
theorem path_ordered (path nums : List Nat) (h : is_valid_jump_path path nums) :
    path.Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  intro i hi
  have he := (h.2.2.2.2 i (by omega)).1
  simpa only [List.getElem_eq_getD 0] using he

/-- Every bounded increasing list occurs in the corresponding consecutive range. -/
theorem bounded_sublist (n a : Nat) (path : List Nat)
    (ho : path.Pairwise (· < ·))
    (hb : ∀ x ∈ path, a ≤ x ∧ x < a + n) : path.Sublist (List.range' a n) := by
  induction n generalizing a path with
  | zero =>
    cases path with
    | nil => simp
    | cons x xs => have := hb x (by simp); omega
  | succ n ih =>
    cases path with
    | nil => simp
    | cons x xs =>
      have hx := hb x (by simp)
      by_cases ha : x = a
      · subst x
        have ht : ∀ y ∈ xs, a + 1 ≤ y ∧ y < (a + 1) + n := by
          intro y hy
          have hyb := hb y (by simp [hy])
          have hxy := (List.pairwise_cons.mp ho).1 y hy
          omega
        simpa [List.range'_succ] using
          (List.Sublist.cons_cons a (ih (a + 1) xs (List.pairwise_cons.mp ho).2 ht))
      · have ht : ∀ y ∈ x :: xs, a + 1 ≤ y ∧ y < (a + 1) + n := by
          intro y hy
          have hyb := hb y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have hxy := (List.pairwise_cons.mp ho).1 y hy; omega
        simpa [List.range'_succ] using
          (List.Sublist.cons a (ih (a + 1) (x :: xs) ho ht))

/-- Every valid path is among the finitely many increasing subsequences. -/
theorem path_enumerated (path nums : List Nat) (h : is_valid_jump_path path nums) :
    path ∈ (List.range nums.length).sublists := by
  apply List.mem_sublists.mpr
  have hb : ∀ x ∈ path, 0 ≤ x ∧ x < 0 + nums.length := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hv : path[i] < nums.length := by
      rw [List.getElem_eq_getD 0]
      exact h.2.2.2.1 i hi
    simpa only [Nat.zero_add] using And.intro (Nat.zero_le path[i]) hv
  simpa [List.range_eq_range'] using bounded_sublist nums.length 0 path (path_ordered path nums h) hb

/-- Decide reachability by enumerating all increasing paths. -/
def reachable (nums : List Nat) : Prop :=
  ∃ path ∈ (List.range nums.length).sublists, valid path nums

/-- Compute finite reachability. -/
instance reachableDecidable (nums : List Nat) : Decidable (reachable nums) :=
  inferInstanceAs (Decidable (∃ path ∈ (List.range nums.length).sublists, valid path nums))

/-- Compare a Boolean candidate with finite reachability. -/
def post (nums : List Nat) (result : Bool) : Prop := (result = true) ↔ reachable nums

/-- Compute the output predicate. -/
instance postDecidable (nums : List Nat) (result : Bool) : Decidable (post nums result) :=
  inferInstanceAs (Decidable ((result = true) ↔ reachable nums))

/-- The finite precondition preserves the original bounds. -/
theorem pre_equiv (nums : List Nat) : pre nums ↔ can_jump_precond nums := by
  constructor
  · rintro ⟨hn, hl, hv⟩
    exact ⟨hn, hl, fun i hi => hv ⟨i, hi⟩⟩
  · rintro ⟨hn, hl, hv⟩
    exact ⟨hn, hl, fun i => hv i i.isLt⟩

/-- Enumerating increasing subsequences preserves the existential contract. -/
theorem post_equiv (nums : List Nat) (result : Bool) (h : can_jump_precond nums) :
    post nums result ↔ can_jump_postcond nums result h := by
  have hr : reachable nums ↔ ∃ path, is_valid_jump_path path nums := by
    constructor
    · rintro ⟨path, _, hv⟩
      exact ⟨path, (valid_equiv path nums).mp hv⟩
    · rintro ⟨path, hv⟩
      exact ⟨path, path_enumerated path nums hv, (valid_equiv path nums).mpr hv⟩
  exact iff_congr Iff.rfl hr

/-- The added large-input mode checks a direct path and its Boolean result. -/
def directPost (nums : List Nat) (result : Bool) : Prop :=
  valid [0, nums.length - 1] nums ∧ result = true

/-- A direct path gives a finite decision without enumerating input subsets. -/
instance directPostDecidable (nums : List Nat) (result : Bool) :
    Decidable (directPost nums result) := by
  unfold directPost
  infer_instance

/-- A checked direct witness reduces the original existential result to its Boolean. -/
theorem direct_post_equiv (nums : List Nat) (result : Bool) (h : can_jump_precond nums)
    (hp : valid [0, nums.length - 1] nums) :
    directPost nums result ↔ can_jump_postcond nums result h := by
  have hr : reachable nums := ⟨[0, nums.length - 1],
    path_enumerated _ nums ((valid_equiv _ nums).mp hp), hp⟩
  rw [← post_equiv nums result h]
  simp only [directPost, hp, true_and, post, hr, iff_true]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode and judge one input and Boolean candidate. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let nums ← (← (← input.getObjVal? "nums").getArr?).toList.mapM natural
  let result ← (← j.getObjVal? "candidate").getBool?
  let accepted := decide (pre nums)
  if let .ok rawCertificate := j.getObjVal? "certificate" then
    let p ← (← (← rawCertificate.getObjVal? "path").getArr?).toList.mapM natural
    return verdict id accepted (if accepted then some (decide (valid p nums)) else none)
  if let .ok rawDirect := j.getObjVal? "direct_boundary" then
    if ← rawDirect.getBool? then
      if accepted && !(decide (valid [0, nums.length - 1] nums)) then
        throw "large-input direct witness is invalid"
      return verdict id accepted (if accepted then some (decide (directPost nums result)) else none)
  pure (verdict id accepted (if accepted then some (decide (post nums result)) else none))

end DiffTest

/-- Interpret jump-game candidates through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
