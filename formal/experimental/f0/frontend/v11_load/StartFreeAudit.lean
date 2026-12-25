import SymAudit
import StartFree

/-!
# Audit of a start-free root

Everything `V11FastAudit` asks, which rules out axioms, searches and the modules that write hints. In addition
the root must be the start-free statement itself, and nothing under it may run `init` or conclude anything
about states. So the row that it stands for cannot have a count of starts or a verdict.
-/

open Lean F0029.B0.V1.Inventory

def startFreeNeeds : List Name :=
  [`StartFreeV11.startsNotEvaluated, `SourceStatementV11.describes, `F0.V11.prepare, `F0.V11.Loads.aroundC,
   `F0.V11.Loads.readCR]

/-- What runs `init`, and what is about the starts or the states that it gives. -/
def evaluated : List Name :=
  [`F0.V11.Loads.initial, `F0.V11.loadWith, `F0.V11.read, `F0.V11.readC, `F0.V11.Bound, `F0.V11.BoundC,
   `F0.V11.Safe, `F0.V11.SafeC, `F0.V11.Violation, `F0.V11.ViolationC, `SourceStatementV11.Claim] ++ closures

def auditStartFree (root : Name) (file : String) : Inspect Unit := do
  let env ← getEnv
  let some info := env.find? root | throwError "no declaration for {root}"
  unless info.type.isAppOfArity `StartFreeV11.StartsNotEvaluated 5 do
    throwError "{root} is not the start-free statement"
  auditFast root startFreeNeeds file
  let used ← constants env root
  for n in evaluated do
    if used.contains n then throwError "{root} evaluates the starts, or concludes something about states: {n}"
  logInfo m!"START-FREE {root}: starts not evaluated"
