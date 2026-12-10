/-! Executed exception-boundary fixture, separate from production judge sources. -/

namespace DiffTest

/-- Raise a real IO exception between two successful fixture decisions. -/
def exceptionCase (value : Lean.Json) : IO (Except String Lean.Json) := do
  let id := (value.getObjValAs? String "id").toOption.getD "invalid-case"
  if id == "check-exception" then
    throw (IO.userError "fixture exception")
  pure (.ok (verdict id true (some true)))

end DiffTest

/-- Exercise the same catch used by production shards with an exceptional callback. -/
def main : IO Unit := DiffTest.runJudgeIO DiffTest.exceptionCase
