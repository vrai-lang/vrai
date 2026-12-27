import Request
import KeyCycles

/-! The CLI's untrusted request reader. Try a deferred-key certificate before
sampling states. The normal request stays available on any unsupported shape.
No proof imports this module. -/

namespace F0.V11.Sym.Make.KeyRequest
open Lean

def candidate (g : Surface.Graph) (m : String) : Option Json := do
  -- Inspect the actions before running init. Don't enumerate the initial
  -- choices of an unrelated model just to decide whether to try these rules.
  let .ok c := Loads.readCR (fun _ _ => .done [.bool false] false) g m | none
  guard (c.constraints.isEmpty && c.base.invariants.isEmpty)
  let .ret _ ← nth c.base.prog.acts (← Loads.initOf g m) | none
  match c.base.scope with
  | .full =>
    let cert ← Keys.propose c.base
    guard (Keys.checkSource g m cert)
    return toJson cert.rounds
  | .projected [("step_properties", _)] [] =>
    let .arms arms ← nth c.base.prog.acts c.base.next | none
    let some _ := Cycles.parse c.base.prog arms | none
    guard (Cycles.automatic g m c.base.scope)
    return .str "cycle"
  | _ => none

def main (args : List String) : IO UInt32 := do
  let ["read", graph, model, most, out] := args | Request.main args
  let g ← graphFile graph
  let info ← Probe.orThrow ((Request.read g model most.toNat!).mapError (F0.V11.Search.admissionText g model))
  let info := match candidate g model with
    | some proof => info.mergeObj (.mkObj [("keyReplay", proof)])
    | none => info
  Probe.save out info
  return 0

end F0.V11.Sym.Make.KeyRequest
