import CanonicalQuote
import V11AssumeQuote
import StatefulAssumptionStatementV11

/-! No search, report or engine output is an input to the proof. -/
namespace PreconditionJob
open Lean Elab F0.V11 StatefulAssumptionStatementV11
open EmptyInitStatementV11 (Start atInit)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

deriving instance ToExpr for Start

/-- Propose literals only. The kernel recomputes all of them. -/
def propose (g : Surface.Graph) (m : String) : Option (Start × List Assumption × Nat) := do
  guard (inScope g m)
  let .ok s := atInit g m Load.ok | none
  let some (as, _) := recover g m s | none
  let .ok (.assumptionFalse i) := (context s as).judge | none
  return (s, as, i)

def inputs : IO (Option (Start × List Assumption × Nat)) := do
  return propose (← graphFile "graph.json") (← IO.FS.readFile "model")

def candidate : IO (Start × List Assumption × Nat) := do
  let some p ← inputs | throw (IO.userError "no failed precondition")
  return p

elab "selectedModel%" : term => return toExpr (← IO.FS.readFile "model")
elab "beforeInit%" : term => return toExpr (← candidate).1
elab "orderedList%" : term => return toExpr (← candidate).2.1
elab "firstFalse%" : term => return toExpr (← candidate).2.2

elab "provePrecondition" : command => do
  if (← inputs).isNone then
    IO.FS.writeFile "declined" "no failed precondition"
    return
  let name := mkIdent `PreconditionJob.checked
  Command.elabCommand (← `(command|
    theorem $name:ident : Claim (inputGraph% "graph.json") selectedModel% orderedList% firstFalse% :=
      certify beforeInit% kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%
        kernel_rfl% kernel_rfl%))

end PreconditionJob

provePrecondition
