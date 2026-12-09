/-! Shared JSON-lines protocol for interpreted problem judges. -/

namespace DiffTest

/-- Read a decimal integer without imposing a machine bound. -/
def integer (j : Lean.Json) : Except String Int := do
  let s ← j.getStr?
  match s.toInt? with
  | some i => pure i
  | none => throw "invalid decimal integer"

/-- Read a decimal natural without imposing a machine bound. -/
def natural (j : Lean.Json) : Except String Nat := do
  let i ← integer j
  if i < 0 then throw "negative natural" else pure i.toNat

/-- Encode independent precondition and postcondition decisions. -/
def verdict (id : String) (pre : Bool) (post : Option Bool) : Lean.Json :=
  Lean.Json.mkObj [("id", Lean.toJson id), ("pre", Lean.toJson pre),
    ("post", match post with | some b => Lean.toJson b | none => Lean.Json.null)]

/-- Encode a case-local decoding or runtime error. -/
def errorVerdict (id : String) (message : String) : Lean.Json :=
  Lean.Json.mkObj [("id", Lean.toJson id), ("pre", Lean.Json.null),
    ("post", Lean.Json.null), ("error", Lean.toJson message)]

/-- Interpret JSON lines, preserving neighboring decisions after a case error. -/
def runJudge (judge : Lean.Json → Except String Lean.Json) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed := Lean.Json.parse line
    let id := ((parsed >>= fun j => j.getObjValAs? String "id").toOption).getD "invalid-case"
    let result ← try
      if (← IO.getEnv "DIFFTEST_FAULT_CASE") == some id then
        throw (IO.userError "injected runtime error")
      pure (match parsed >>= judge with
        | .ok result => result
        | .error message => errorVerdict id message)
    catch _ => pure (errorVerdict id "unexpected_exception")
    output.putStrLn ("VERDICT " ++ result.compress)

end DiffTest
