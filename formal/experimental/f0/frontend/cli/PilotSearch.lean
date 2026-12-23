import Pilot
import BoundSearch

/-! Untrusted proposals. The audit rejects a proof that imports this module. -/
namespace Pilot
open F0.Canonical Frontend SourceDraft

/-- Where each start and each successor sits in a proposed closure. -/
def locate (c : Context) (vs : List SourceSem.Val) : List (List Nat) :=
  (c.starts :: vs.map c.edges).map fun (xs : List SourceSem.Val) =>
    xs.map fun x => vs.findIdx fun v => decide (v = x)

def refuse {α} (reason : String) : IO α := do
  IO.FS.writeFile "refusal" reason
  throw (IO.userError reason)

def propose : IO Unit := do
  let g ← BoundFinite.input
  let m ← readModel
  let .ok c := read g m | refuse "unsupported source"
  IO.FS.writeFile "scope.json" (report c).compress
  if !(omitted c.plan).isEmpty && (← IO.FS.readFile "consent") != "yes" then
    refuse "projection consent required"
  let some fuel := (← IO.FS.readFile "limit").toNat? | throw (IO.userError "missing budget")
  let w ← match strategy c none with
    | .finite => match BoundFinite.propose g m fuel with
      | .error reason => refuse reason
      | .ok w => pure (some w)
    -- Extractability does not imply safety. Prefer a short replayable failure
    -- to a symbolic attempt. An inconclusive probe supplies no proof premise.
    | _ => match BoundFinite.propose g m (min fuel 16) with
      | .ok w => pure (if w.failure.isSome then some w else none)
      | .error _ => pure none
  let slots := match w with
    | some w => if w.failure.isNone then locate c w.states else []
    | none => []
  IO.FS.writeFile "slots.json" (Lean.toJson slots).compress
  IO.FS.writeFile "packet.json" (packet c w).compress
  IO.FS.writeFile "candidate.json" (Lean.toJson w).compress

end Pilot
