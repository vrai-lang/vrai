import KeyCycles
import Report

/-! Reconstruct the key certificate from the original request. A one-use
map takes a round count. A collective reset requires the step theorem.
The kernel checks either proof on the entire quoted graph. -/

namespace KeyEvidence
open Lean F0.V11

def dependencies (steps : Bool) : List Name :=
  ``inductionSafe :: if steps then
    [``Sym.Cycles.automatic_safe, ``Sym.Cycles.verify_safe, ``Sym.Cycles.arms_ok,
     ``Sym.Cycles.covered, ``Sym.Cycles.write_ok, ``Sym.Cycles.property_ok]
  else
    [``Sym.Keys.source_safe, ``Sym.Keys.verify_safe, ``Sym.Keys.initial_ok,
     ``Sym.Keys.replay_ok, ``Sym.Keys.body_ok, ``Sym.Keys.guard_ok]

def check (steps : Bool) : IO Unit := do
  for name in ["sym.json", "rank.json"] do
    if ← System.FilePath.pathExists name then throw (IO.userError "two symbolic certificates")
  let some covers ← Report.covers | throw (IO.userError "missing key proposal")
  unless covers.steps == steps && !covers.requests && covers.ranking.isNone do
    throw (IO.userError "key proposal drift")
  let proof ← if steps then pure (Json.str "cycle") else do
    let .ok p := read (← Report.source) (← Report.model) | throw (IO.userError "key source")
    let some cert := Sym.Keys.propose p | throw (IO.userError "key action")
    pure (toJson cert.rounds)
  let expected := Json.mkObj [("proof", proof), ("request", .str (← IO.FS.readFile "request"))]
  unless (← IO.FS.readFile "key.json") == expected.compress do
    throw (IO.userError "key evidence drift")

end KeyEvidence
