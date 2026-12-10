/-! Executable queue contracts, retaining the original generic element type. -/

namespace DiffTest

/-- Every queue and element satisfy the input predicate. -/
def pre {T : Type} (_q : VerifiableQueue T) (_v : T) : Prop := True

/-- Decide the total queue input predicate. -/
instance preDecidable {T : Type} (q : VerifiableQueue T) (v : T) :
    Decidable (pre q v) := inferInstanceAs (Decidable True)

/-- The candidate has exactly the old FIFO list followed by the new element. -/
def post {T : Type} (q : VerifiableQueue T) (v : T) (result : VerifiableQueue T) : Prop :=
  result.data = q.data ++ [v]

/-- Decide finite list equality using the element type's constructive equality. -/
instance postDecidable {T : Type} [DecidableEq T]
    (q : VerifiableQueue T) (v : T) (result : VerifiableQueue T) :
    Decidable (post q v result) := inferInstanceAs (Decidable (_ = _))

/-- The executable input predicate equals the unchanged original for every type. -/
theorem pre_equiv {T : Type} (q : VerifiableQueue T) (v : T) :
    pre q v ↔ enqueue_precond q v := Iff.rfl

/-- Finite list equality is equivalent to both original output conjuncts. -/
theorem post_equiv {T : Type} (q : VerifiableQueue T) (v : T)
    (result : VerifiableQueue T) (h : enqueue_precond q v) :
    post q v result ↔ enqueue_postcond q v result h := by
  simp [post, enqueue_postcond, VerifiableQueue.is_valid, VerifiableQueue.view]

#print axioms pre_equiv
#print axioms post_equiv

/-- Decode integer elements for the concrete native generic instantiation. -/
def queue (j : Lean.Json) : Except String (VerifiableQueue Int) := do
  let values ← (← j.getArr?).mapM integer
  pure ⟨values.toList⟩

/-- Decide an input and its candidate without evaluating the original implementation. -/
def judgeCase (j : Lean.Json) : Except String Lean.Json := do
  let id ← (← j.getObjVal? "id").getStr?
  let input ← j.getObjVal? "input"
  let q ← queue (← input.getObjVal? "queue")
  let v ← integer (← input.getObjVal? "v")
  let result ← queue (← j.getObjVal? "candidate")
  let accepted := decide (pre q v)
  pure (verdict id accepted (if accepted then some (decide (post q v result)) else none))

end DiffTest

/-- Run the queue judge through the shared interpreted protocol. -/
def main : IO Unit := DiffTest.runJudge DiffTest.judgeCase
