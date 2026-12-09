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

/-- Interpret one JSON case per line, failing on malformed input. -/
def runJudge (judge : Lean.Json → Except String Lean.Json) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Lean.Json.parse line >>= judge with
    | .ok result => output.putStrLn ("VERDICT " ++ result.compress)
    | .error message => throw (IO.userError message)

end DiffTest
