import ExcludedCert
import Report

/-! The engine proposes a named trace. The kernel replays the literal
states, recomputing every transition and the first failing invariant. -/
open Lean Elab Command F0.V11
set_option Elab.async false
set_option maxRecDepth 65536

elab "excludedIndex%" : term => do
  let report ← IO.FS.readFile "engine.json"
  let .ok i := (Json.parse report >>= (·.getObjValAs? Nat "excluded_invariant"))
    | throwError "no invariant"
  return toExpr i

def excludedTrace : List V := trace% "excluded.json"
def excludedIndex : Nat := excludedIndex%
elab "rawContext%" : term => do
  return toExpr (← contextFile "graph.json" (← Report.model))

def excludedContext : F0.V11.Context := rawContext%
def excludedSlots := excludedContext.constraints.map (·.source.setting)

run_cmd do
  unless ExcludedStatementV11.accepts excludedContext excludedIndex excludedTrace do
    IO.FS.writeFile "open" "no excluded successor witness"
    return
  elabCommand (← `(theorem $(mkIdent `excludedResult) :
      ExcludedStatementV11.Claim (inputGraph% "graph.json") modelName%
        excludedSlots excludedIndex excludedTrace :=
    ExcludedStatementV11.proved (c := excludedContext) kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%))
