/-! Finite decisions for unbounded knapsack contracts. -/

namespace DiffTest

/-- Decide every bounded input clause over finite index types. -/
def pre (w v : List Nat) (cap : Nat) : Prop :=
  w.length = v.length ∧ w.length > 0 ∧ cap ≤ 1000 ∧
  (∀ i : Fin w.length, w.getD i 0 > 0) ∧
  (∀ i : Fin w.length, w.getD i 0 ≤ 1000) ∧
  (∀ i : Fin v.length, v.getD i 0 ≤ 1000)

/-- Execute the finite input predicate. -/
instance (w v : List Nat) (cap : Nat) : Decidable (pre w v cap) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Finite indices preserve all original precondition clauses. -/
theorem pre_equiv (w v : List Nat) (cap : Nat) :
    pre w v cap ↔ solve_knapsack_unbounded_precond w v cap := by
  simp only [pre, solve_knapsack_unbounded_precond]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨a, b, c, fun i hi => d ⟨i, hi⟩,
      fun i hi => e ⟨i, hi⟩, fun i hi => f ⟨i, hi⟩⟩
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨a, b, c, fun i => d i i.isLt,
      fun i => e i i.isLt, fun i => f i i.isLt⟩

/-- Sum pairwise products using a structural recursion. -/
def dot : List Int → List Int → Int
  | c :: cs, w :: ws => c * w + dot cs ws
  | _, _ => 0

/-- Relate the original accumulator to the structural sum. -/
theorem fold_dot (cs ws : List Int) (a : Int) :
    (cs.zip ws).foldl (fun acc p => acc + p.1 * p.2) a = a + dot cs ws := by
  induction cs generalizing ws a with
  | nil => simp [dot]
  | cons c cs ih =>
    cases ws with
    | nil => simp [dot]
    | cons w ws => simp [dot, ih, add_assoc]

/-- Nonnegative counts and weights give a nonnegative total. -/
theorem dot_nonneg (cs : List Int) (ws : List Nat)
    (hn : ∀ i, i < cs.length → 0 ≤ cs.getD i 0) :
    0 ≤ dot cs (list_nat_to_int ws) := by
  induction cs generalizing ws with
  | nil => simp [dot]
  | cons c cs ih =>
    cases ws with
    | nil => simp [list_nat_to_int, dot]
    | cons w ws =>
      have hc := hn 0 (by simp)
      have ht : ∀ i, i < cs.length → 0 ≤ cs.getD i 0 := by
        intro i hi
        simpa using hn (i + 1) (by simpa using hi)
      simpa [list_nat_to_int, dot] using
        add_nonneg (mul_nonneg (by simpa using hc) (Int.natCast_nonneg w)) (ih ws ht)

/-- Every feasible count is bounded by the capacity because weights are positive. -/
theorem counts_bound (cs : List Int) (ws : List Nat) (cap : Int)
    (hl : cs.length = ws.length)
    (hn : ∀ i, i < cs.length → 0 ≤ cs.getD i 0)
    (hp : ∀ i, i < ws.length → 0 < ws.getD i 0)
    (hw : dot cs (list_nat_to_int ws) ≤ cap) :
    ∀ c ∈ cs, 0 ≤ c ∧ c ≤ cap := by
  induction cs generalizing ws cap with
  | nil => simp
  | cons c cs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      have hc : 0 ≤ c := by simpa using hn 0 (by simp)
      have hpw : 0 < w := by simpa using hp 0 (by simp)
      have hnt : ∀ i, i < cs.length → 0 ≤ cs.getD i 0 := by
        intro i hi
        simpa using hn (i + 1) (by simpa using hi)
      have hpt : ∀ i, i < ws.length → 0 < ws.getD i 0 := by
        intro i hi
        simpa using hp (i + 1) (by simpa using hi)
      have htail := dot_nonneg cs ws hnt
      have hmul : c ≤ c * (w : Int) := by
        have : (1 : Int) ≤ w := by omega
        nlinarith
      have hw' : c * (w : Int) + dot cs (list_nat_to_int ws) ≤ cap := by
        simpa [list_nat_to_int, dot] using hw
      have ht := ih ws cap (by simpa using hl) hnt hpt (by nlinarith)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hc, by omega⟩
      · exact ht x hx

/-- Enumerate all count lists of a fixed length with entries in zero through capacity. -/
def vectors (cap : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (List.range (cap + 1)).flatMap fun (c : Nat) =>
      (vectors cap n).map fun cs => (c : Int) :: cs

/-- Membership in the finite enumeration is exactly the length and entry bounds. -/
theorem mem_vectors (cap n : Nat) (cs : List Int) :
    cs ∈ vectors cap n ↔ cs.length = n ∧ ∀ c ∈ cs, 0 ≤ c ∧ c ≤ (cap : Int) := by
  induction n generalizing cs with
  | zero =>
    cases cs <;> simp [vectors]
  | succ n ih =>
    cases cs with
    | nil => simp [vectors]
    | cons c cs =>
      simp only [vectors, List.mem_flatMap, List.mem_map,
        List.cons.injEq, ih, List.length_cons, Nat.add_right_cancel_iff,
        List.forall_mem_cons]
      constructor
      · rintro ⟨a, ha, tail, ⟨hlen, hb⟩, heq, rfl⟩
        have ha' := List.mem_range.mp ha
        subst c
        exact ⟨hlen, ⟨by omega, by omega⟩, hb⟩
      · rintro ⟨hlen, ⟨hc, hb⟩, ht⟩
        refine ⟨c.toNat, List.mem_range.mpr (by omega), cs, ⟨hlen, ht⟩, ?_, rfl⟩
        omega

/-- Check strategy validity over its finite positions. -/
def valid (cs ws : List Int) (cap : Int) : Prop :=
  cs.length = ws.length ∧ (∀ i : Fin cs.length, 0 ≤ cs.getD i 0) ∧
    total_weight cs ws ≤ cap

/-- Execute finite strategy validity. -/
instance (cs ws : List Int) (cap : Int) : Decidable (valid cs ws cap) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Finite strategy indices preserve the original validity predicate. -/
theorem valid_equiv (cs ws : List Int) (cap : Int) :
    valid cs ws cap ↔ is_valid_strategy cs ws cap := by
  constructor
  · rintro ⟨hl, hn, hw⟩
    exact ⟨hl, fun i hi => hn ⟨i, hi⟩, hw⟩
  · rintro ⟨hl, hn, hw⟩
    exact ⟨hl, fun i => hn i i.isLt, hw⟩

/-- Enumerate the universal upper bound and existential attainment clauses. -/
def post (w v : List Nat) (cap result : Nat) : Prop :=
  (∀ cs ∈ vectors cap w.length,
    valid cs (list_nat_to_int w) (Int.ofNat cap) →
      total_value cs (list_nat_to_int v) ≤ (result : Int)) ∧
  (∃ cs ∈ vectors cap w.length,
    valid cs (list_nat_to_int w) (Int.ofNat cap) ∧
      total_value cs (list_nat_to_int v) = (result : Int))

/-- Execute both bounded strategy quantifiers. -/
instance (w v : List Nat) (cap result : Nat) : Decidable (post w v cap result) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every originally valid strategy appears in the finite population. -/
theorem valid_mem (w v : List Nat) (cap : Nat)
    (hp : solve_knapsack_unbounded_precond w v cap) (cs : List Int)
    (hv : is_valid_strategy cs (list_nat_to_int w) (Int.ofNat cap)) :
    cs ∈ vectors cap w.length := by
  have hl : cs.length = w.length := by
    simpa [list_nat_to_int] using hv.1
  apply (mem_vectors cap w.length cs).mpr
  refine ⟨hl, counts_bound cs w cap hl hv.2.1 hp.2.2.2.1 ?_⟩
  simpa [total_weight, fold_dot] using hv.2.2

/-- The finite upper bound and attainment predicates equal the unchanged original. -/
theorem post_equiv (w v : List Nat) (cap result : Nat)
    (hp : solve_knapsack_unbounded_precond w v cap) :
    post w v cap result ↔ solve_knapsack_unbounded_postcond w v cap result hp := by
  constructor
  · rintro ⟨upper, attain⟩
    refine ⟨?_, ?_⟩
    · intro cs hv
      exact upper cs (valid_mem w v cap hp cs hv) ((valid_equiv _ _ _).mpr hv)
    · rcases attain with ⟨cs, _, hv, heq⟩
      exact ⟨cs, (valid_equiv _ _ _).mp hv, heq⟩
  · rintro ⟨upper, cs, hv, heq⟩
    exact ⟨fun cs _ h => upper cs ((valid_equiv _ _ _).mp h),
      cs, valid_mem w v cap hp cs hv, (valid_equiv _ _ _).mpr hv, heq⟩

/-- Decide the original predicate for a supplied witness or competitor. -/
def certificate (w v : List Nat) (cap result : Nat) (counts : List Int) (competitor : Bool) : Prop :=
  valid counts (list_nat_to_int w) (cap : Int) ∧
    (if competitor then total_value counts (list_nat_to_int v) ≤ (result : Int)
     else total_value counts (list_nat_to_int v) = (result : Int))

/-- Supplied finite certificates have executable decisions. -/
instance certificateDecidable (w v : List Nat) (cap result : Nat) (counts : List Int) (competitor : Bool) : Decidable (certificate w v cap result counts competitor) := by
  unfold certificate
  infer_instance

/-- The supplied certificate instantiates the original quantified body. -/
theorem certificate_equiv (w v : List Nat) (cap result : Nat) (counts : List Int) (competitor : Bool) :
    certificate w v cap result counts competitor ↔ is_valid_strategy counts (list_nat_to_int w) (cap : Int) ∧
      (if competitor then total_value counts (list_nat_to_int v) ≤ (result : Int)
       else total_value counts (list_nat_to_int v) = (result : Int)) := by
  exact and_congr (valid_equiv counts (list_nat_to_int w) (cap : Int)) Iff.rfl

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode one candidate and decide its contracts without invoking an implementation. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let w ← (← (← input.getObjVal? "weights").getArr?).toList.mapM natural
  let v ← (← (← input.getObjVal? "values").getArr?).toList.mapM natural
  let cap ← natural (← input.getObjVal? "capacity")
  let result ← natural (← j.getObjVal? "candidate")
  let accepted := decide (pre w v cap)
  if !accepted then return verdict id false none
  let checked ← match j.getObjVal? "certificate" with
    | .error _ => pure (decide (post w v cap result))
    | .ok supplied => do
      let counts ← (← supplied.getArr?).toList.mapM integer
      let kind ← (← j.getObjVal? "certificate_kind").getStr?
      pure (decide (certificate w v cap result counts (kind == "lemma")))
  pure (verdict id true (some checked))

end DiffTest

/-- Run the knapsack judge using Lean's interpreter. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
