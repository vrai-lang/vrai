import FairPastQuote
import CanonicalQuote

/-! Only literal data enters this module. The separate release step checks its compiled theorem. -/
open Lean F0.V11 FairPastStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

elab "fairModel%" : term => return toExpr (← IO.FS.readFile "model")

elab "fairInput%" : term => do
  let some x := readFair (← graphFile "graph.json") (← IO.FS.readFile "model")
    | throwError "unsupported query"
  return toExpr x

def fairData {α} (field : String) (read : Json → Except String α) : IO α := do
  match (← fileJson "fair.json").getObjVal? field >>= read with
  | .ok a => pure a
  | .error e => throw (.userError e)

elab "fairStates%" : term => return toExpr (F0.V11.build (← fairData "states" valuesOf))
elab "fairWays%" : term => return toExpr (← fairData "ways" (F0.V11.Map.ofJson Way.ofJson))
elab "fairHistories%" : term => do
  let .past hs ← fairData "product" Kept.ofJson | throwError "missing histories"
  return toExpr hs
elab "fairTrace%" : term => return toExpr (← fairData "trace" valuesOf)
elab "fairIndex%" : term => return toExpr (← fairData "at" (fromJson? (α := Nat)))
elab "fairLoop%" : term => return toExpr (← fairData "loop" Loop.ofJson)

namespace FairJob
def subject : Surface.Graph := inputGraph% "graph.json"
def model : String := fairModel%
def query : Input := fairInput%
def states : Tree := fairStates%
theorem bound : readFair subject model = some query := kernel_rfl%
end FairJob
