import ReadBackPackets
import ReadBackIR

namespace F0029.RustSearch.ReadBack.Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def header (p : Packet) (ir : SpockIR.Program) : Option Nominal := do
  nominal (← source p.graph p.id.model) ir

def linked (p : Packet) : Bool := (do
  let l ← source p.graph p.id.model
  calls p l (← nominal l p.program)).isSome

theorem identities : (header tail tail.program).map (·.handlerId) = some 2 ∧
    (header zero zero.program).map (·.handlerId) = some 3 ∧ linked tail ∧ linked zero := by
  decide +kernel

/-- This check never reads the target model name or any row. -/
theorem crossed : header tail zero.program = none ∧ header zero tail.program = none := by
  decide +kernel

/-- Isolate the nominal comparison. Keep the selected field layout,
    including its payload spelling, and swap *only* the definition names. -/
def exchanged : SpockIR.Program :=
  {tail.program with types := tail.program.types.map fun d =>
    {d with name := match d.name with
      | "Tail" => "Zero"
      | "Zero" => "Tail"
      | name => name}}

theorem renamed : header tail exchanged = none := by decide +kernel

/-- Keep all tables, spans, payload and model name. Switch the actual new
    callee to the other implementation, which is present in the same IR. -/
def redirect (p : Packet) (callee : Nat) : Packet :=
  let pr := p.program
  let actions := pr.actions.map fun a =>
    match a.body with
    | .bind h _ [] k => {a with body := .bind h callee [] k}
    | _ => a
  {p with program := {pr with actions}}

theorem crossedCalls :
    header tail (redirect tail 6).program = header tail tail.program ∧
    linked (redirect tail 6) = false ∧ linked (redirect zero 3) = false := by
  decide +kernel

end F0029.RustSearch.ReadBack.Tests
