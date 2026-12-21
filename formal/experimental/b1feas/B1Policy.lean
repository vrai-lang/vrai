import B1Compare
import B1Equiv
import RustSearchValidation

/- Observe existing replay predicates in isolation. No scope witness,
   packet acceptance, receipt, or new policy is constructed. -/
namespace B1Feas
open F0029 F0029.RustSearch Pipeline

def probe (id : String) : IO Unit := do
  let p ← load id
  let ir := p.ir
  let m := ir.prog.model.name
  let g ← IO.ofExcept (_root_.Surface.decodeGraph (← readJson s!"{id}/graph.json"))
  let some c := Machine.produce g m | throw (IO.userError "no core")
  unless p.ready && compareIR ir c.model 32 do throw (IO.userError s!"comparison {id}")
  let rows ← IO.ofExcept (CertifiedRun.readRows ir.prog (← readJson s!"{id}/rows.json") "rows")
  let some ss := sourceRows ir.prog rows | throw (IO.userError "mapping")
  let tr := (coreRows ir.prog rows).reverse
  let some last := tr.head? | throw (IO.userError "empty")
  let step := c.model.evA (Model.env last) c.model.next
  let slot := c.source.index 0
  let why := if id == "die_hard" then Finite.Failure.invariant 0 slot "State" "not_solved"
    else .invariant 0 slot "S" "inv"
  let named := SourceSem.Failure.predicateFalse slot
  let raw := replayB ir 0 rows
  let translated := Witness.replayNamedInvC c.model tr slot
  let source := SourceSem.checkReported g m ss named
  let fin := Finite.accepts c (.failure why tr)
  let dead := Finite.accepts c (.failure .deadlock tr)
  let blocked := SourceSem.checkReported g m ss .deadlock
  let engine := SourceSem.engineNames g m ss named
  let fault := SourceSem.checkReported g m ss .stepFault
  let expected := id == "die_hard" || id == "both"
  let terminalOnly := id == "require"
  let diverge := id == "conflict"
  let err := !expected && !terminalOnly
  let n := if id == "die_hard" then 6 else if id == "mixed" || id == "enabled" then 1 else 0
  let reason := if expected then why else if terminalOnly then .deadlock else .stepFault
  unless decide (Finite.diagnose c last = some reason) && ir.prog.model.deadlock &&
      slot == (if id == "die_hard" then 1 else 0) && step.1.length == n && step.2 == err &&
      raw == expected && fin == expected && source == expected &&
      translated == (expected || diverge) && engine == (expected || diverge) &&
      dead == terminalOnly && blocked == terminalOnly && fault == (err && !diverge) do
    throw (IO.userError s!"{id} replay or diagnosis drift")
  IO.println s!"{id} {repr (Finite.diagnose c last)} step={step.1.length}/{step.2} ir={raw} translated={translated} core={fin} source={source} engine={engine} dead={dead}/{blocked} fault={fault}"

#eval ["die_hard","both","require","conflict","enabled","mixed","only"].forM probe
end B1Feas
