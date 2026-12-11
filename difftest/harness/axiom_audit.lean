import Lean

/-! Track admission dependencies across the unchanged-original boundary. -/

namespace DiffTestAudit

/-- Environment captured before the protocol and restatement are elaborated. -/
initialize originalEnvironment : IO.Ref (Option Lean.Environment) ← IO.mkRef none

/-- Collect reachable declarations while stopping at the original environment. -/
partial def dependencies (original env : Lean.Environment) (pending : List Lean.Name)
    (seen : Lean.NameSet := {}) : Lean.NameSet :=
  match pending with
  | [] => seen
  | name :: rest => Id.run do
    if seen.contains name then
      return dependencies original env rest seen
    let seen := seen.insert name
    if (original.find? name).isSome || name == ``sorryAx then
      return dependencies original env rest seen
    let some info := env.find? name | return dependencies original env rest seen
    let mut next := info.type.getUsedConstants.toList
    if let some value := info.value? (allowOpaque := true) then
      next := value.getUsedConstants.toList ++ next
    if let .inductInfo value := info then
      next := value.ctors ++ next
    return dependencies original env (next ++ rest) seen

/-- Reject new admission paths and identify original declarations carrying admissions. -/
def check (names : Array Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let some original ← originalEnvironment.get
    | throwError "missing original environment"
  let env := (← Lean.getEnv).setExporting false
  for name in names do
    let seen := dependencies original env [name]
    if seen.contains ``sorryAx then
      throwError "restatement introduces sorryAx in {name}"
    let mut inherited := #[]
    for dependency in seen do
      if (original.find? dependency).isSome && dependency != ``sorryAx then
        let axioms ← Lean.collectAxioms dependency
        if axioms.contains ``sorryAx then
          inherited := inherited.push dependency.toString
    let axioms ← Lean.collectAxioms name
    let record := Lean.Json.mkObj [
      ("theorem", Lean.toJson name.toString),
      ("axioms", Lean.toJson (axioms.map Lean.Name.toString)),
      ("original_sorry_dependencies", Lean.toJson (inherited.qsort (· < ·)))]
    Lean.logInfo m!"DIFFTEST_AXIOM_AUDIT {record.compress}"

end DiffTestAudit
