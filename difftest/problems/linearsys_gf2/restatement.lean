/-! Finite decisions for binary linear-system contracts, including ragged rows. -/

namespace DiffTest

/-- Enumerate every binary vector of a given length. -/
def bitVectors : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (bitVectors n).map (0 :: ·) ++ (bitVectors n).map (1 :: ·)

/-- Membership in the enumeration is exactly binary entries of the given length. -/
theorem mem_bitVectors (n : Nat) (x : List Nat) :
    x ∈ bitVectors n ↔ x.length = n ∧ ∀ v ∈ x, v = 0 ∨ v = 1 := by
  induction n generalizing x with
  | zero => cases x <;> simp [bitVectors]
  | succ n ih =>
    cases x with
    | nil => simp [bitVectors]
    | cons a xs =>
      simp only [bitVectors, List.mem_append, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.add_right_cancel_iff, List.forall_mem_cons]
      constructor
      · rintro (⟨ys, hx, ha, hxs⟩ | ⟨ys, hx, ha, hxs⟩)
        · subst ys a
          exact ⟨(ih xs).mp hx |>.1, Or.inl rfl, (ih xs).mp hx |>.2⟩
        · subst ys a
          exact ⟨(ih xs).mp hx |>.1, Or.inr rfl, (ih xs).mp hx |>.2⟩
      · rintro ⟨hlen, (rfl | rfl), hbits⟩
        · exact Or.inl ⟨xs, (ih xs).mpr ⟨hlen, hbits⟩, rfl, rfl⟩
        · exact Or.inr ⟨xs, (ih xs).mpr ⟨hlen, hbits⟩, rfl, rfl⟩

/-- Decide the original input clauses over finite list membership. -/
def pre (matrix : List (List Nat)) (b : List Nat) : Prop :=
  matrix.length > 0 ∧ (matrix.getD 0 []).length > 0 ∧
  matrix.length = b.length ∧ matrix.length ≤ 100 ∧ (matrix.getD 0 []).length ≤ 100 ∧
  (∀ row ∈ matrix, ∀ x ∈ row, x = 0 ∨ x = 1) ∧ (∀ x ∈ b, x = 0 ∨ x = 1)

/-- Compute the input predicate without introducing rectangularity. -/
instance preDecidable (matrix : List (List Nat)) (b : List Nat) : Decidable (pre matrix b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Decide the original dot products over the finite row indices. -/
def solution (matrix : List (List Nat)) (b x : List Nat) : Prop :=
  x.length = (matrix.getD 0 []).length ∧
  ∀ i : Fin matrix.length,
    ((List.range x.length).foldl
      (fun acc j => acc + (matrix.getD i.val []).getD j 0 * x.getD j 0) 0) % 2 = b.getD i.val 0

/-- Compute candidate satisfaction using natural arithmetic and default-zero indexing. -/
instance solutionDecidable (matrix : List (List Nat)) (b x : List Nat) :
    Decidable (solution matrix b x) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _ : Fin matrix.length, _))

/-- Preserve successful outputs and enumerate binary assignments for an absent output. -/
def post (matrix : List (List Nat)) (b : List Nat) : Option (List Nat) → Prop
  | some x => solution matrix b x
  | none => ∀ x ∈ bitVectors (matrix.getD 0 []).length, ¬ solution matrix b x

/-- Compute the finite output predicate, enumerating assignments only for None. -/
instance postDecidable (matrix : List (List Nat)) (b : List Nat) (result : Option (List Nat)) :
    Decidable (post matrix b result) := by
  cases result <;> unfold post <;> infer_instance

/-- The executable input predicate is the unchanged original precondition. -/
theorem pre_equiv (matrix : List (List Nat)) (b : List Nat) :
    pre matrix b ↔ solve_linear_system_gf2_precond matrix b := Iff.rfl

/-- The finite row quantifier preserves the original solution predicate. -/
theorem solution_equiv (matrix : List (List Nat)) (b x : List Nat) :
    solution matrix b x ↔ is_solution matrix b x := by
  constructor
  · rintro ⟨hlen, rows⟩
    exact ⟨hlen, fun i hi => rows ⟨i, hi⟩⟩
  · rintro ⟨hlen, rows⟩
    exact ⟨hlen, fun i => rows i.val i.isLt⟩

/-- Finite enumeration is equivalent to the original universal binary-vector clause. -/
theorem post_equiv (matrix : List (List Nat)) (b : List Nat) (result : Option (List Nat))
    (h : solve_linear_system_gf2_precond matrix b) :
    post matrix b result ↔ solve_linear_system_gf2_postcond matrix b result h := by
  cases result with
  | some x => exact solution_equiv matrix b x
  | none =>
    constructor
    · intro hall x hlen hbits hs
      exact hall x ((mem_bitVectors _ x).mpr ⟨hlen, hbits⟩)
        ((solution_equiv matrix b x).mpr hs)
    · intro hall x hx hs
      obtain ⟨hlen, hbits⟩ := (mem_bitVectors _ x).mp hx
      exact hall x hlen hbits ((solution_equiv matrix b x).mp hs)

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode a natural-valued vector. -/
def decodeVector (j : Lean.Json) : Except String (List Nat) := do
  pure (← (← j.getArr?).mapM natural).toList

/-- Decode one candidate and independently decide its input and output contracts. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let matrix := (← (← (← input.getObjVal? "matrix").getArr?).mapM decodeVector).toList
  let b ← decodeVector (← input.getObjVal? "b")
  let candidate ← j.getObjVal? "candidate"
  let result ← if candidate == Lean.Json.null then pure none
    else do pure (some (← decodeVector candidate))
  let accepted := decide (pre matrix b)
  pure (verdict id accepted (if accepted then some (decide (post matrix b result)) else none))

end DiffTest

/-- Run the interpreted linear-system judge through the shared exception boundary. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
