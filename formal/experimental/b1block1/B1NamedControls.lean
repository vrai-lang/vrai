import B1Named
import B1Compare
import B1InventoryControls

namespace B1.Controls
open B1Feas F0029 F0029.RustSearch Pipeline

#eval do
  let p ← load "arms40"
  let ir := p.ir
  let m := p.produced
  let n := Fuel.budget ir m
  unless Fuel.height p.lifted.next == 2 && Fuel.height m.next == 40 && n == 40 &&
      !compareIR ir m 32 && Fuel.profile.test ir m do
    throw (IO.userError "comparison must cover the emitted spine")
  let .any (x :: y :: rest) := p.lifted.next | throw (IO.userError "missing flat arms")
  for xs in [y :: x :: rest, x :: rest, x :: x :: rest] do
    if Fuel.profile.test ir {m with next := .any xs} then
      throw (IO.userError "changed choice accepted")

def exercise (id : String) : IO Unit := do
  let p ← load id
  let ir := p.ir
  let call := strict ir.prog.model.name
  let g ← graph id
  let some r := scope g call | throw (IO.userError s!"scope refused {id}")
  let some c := Machine.produce g call.model | throw (IO.userError "core")
  unless accepts g call r.layout && p.ready && ir.prog.model.deadlock && c.model.deadlock &&
      Fuel.profile.test ir c.model do throw (IO.userError s!"precondition {id}")
  let rows ← IO.ofExcept (CertifiedRun.readRows ir.prog (← readJson s!"{id}/rows.json") "rows")
  let some ss := sourceRows ir.prog rows | throw (IO.userError "rows")
  let tr := Named.trace ir rows
  let some u := rows.getLast? | throw (IO.userError "empty IR rows")
  let some v := tr.head? | throw (IO.userError "empty core rows")
  let some s := ss.getLast? | throw (IO.userError "empty source rows")
  let .ready ctx _ := SourceSem.load g call.model | throw (IO.userError "source load")
  let .done ys fault := SourceSem.step ctx s | throw (IO.userError "source gap")
  let step := c.model.evA (Model.env v) c.model.next
  let some first := r.layout.sites[0]? | throw (IO.userError "no request")
  let [a,b] := first.written.key | throw (IO.userError "key")
  let j := first.physical
  let old := Witness.replayNamedInvC c.model tr j
  let guarded := Named.translated c.model tr j
  let raw := replayB ir 0 rows
  let fin := Finite.accepts c (.failure (.invariant 0 j a b) tr)
  let src := SourceSem.checkReported g call.model ss (.predicateFalse j)
  let pass := Named.check (call := call) c r.layout ir rows 0
  let good := id == "die_hard" || id == "both"
  let expectedFault := !good && id != "require"
  unless fault == expectedFault && step.2 == fault &&
      (ir.successors u).toOption.isNone == fault &&
      step.1.length == ys.length && pass == good && raw == good && fin == good &&
      src == good && guarded == good && old == (good || id == "conflict") &&
      (Finite.accepts c (.failure .deadlock tr) == (id == "require")) do
    throw (IO.userError s!"final replay {id} {fault} {step.2} {pass} {raw} {fin} {src} {old}")
  if good then
    let extra : SpockIR.Action := ⟨"unused",0,[],.bind 0 0 [] .stop⟩
    let other := {ir with prog := {ir.prog with actions := ir.prog.actions.push extra}}
    unless !CertifiedRun.continuationFree other.prog &&
        !Named.check (call := call) c r.layout other rows 0 &&
        !Named.check (call := call) c r.layout ir rows 1 &&
        !Named.check (call := call) c r.layout ir [] 0 do
      throw (IO.userError "order, ordinal or empty trace accepted")
  IO.println s!"{id} last={ys.length}/{fault} stock={old} guarded={guarded} four={pass}"

#eval ["die_hard","both","require","conflict","enabled","mixed","only"].forM exercise

end B1.Controls
