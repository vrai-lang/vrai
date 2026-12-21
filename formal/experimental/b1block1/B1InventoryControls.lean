import B1Agreement
import SurfaceQuote

namespace B1.Controls
open Surface

def strict (m : String) : Scope.Invocation :=
  ⟨m,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",m),("root",".")]⟩

def graph (id : String) : IO Graph := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"{id}/graph.json") >>= Surface.decodeGraph)

def inventory (id name : String) (δ : Nat) (explicit : Bool) : IO Unit := do
  let g ← graph id
  let call := strict name
  let some h := header g call | throw (IO.userError s!"{id} header")
  let some l := h.layout call | throw (IO.userError s!"{id} layout")
  let b := l.binding
  let written := match b.deadlock with | .explicit _ true _ _ => true | _ => false
  unless cross g call l && l.delta == δ && explicit == written do
    throw (IO.userError s!"{id} bad agreement {repr l}")
  unless (l.sites.map Site.physical) == (List.range l.sites.length).map (δ + ·) do
    throw (IO.userError "ordinal offset")
  IO.println s!"{id} slots={repr b.slots} policy={repr b.deadlock} bounds={repr b.generated}"
  if id == "die_hard" then return
  let [x,y,z] := l.sites | throw (IO.userError "missing occurrences")
  unless x.written.key == z.written.key && x.written.lo != z.written.lo &&
      x.declaration == z.declaration && x.written.index == 0 && z.written.index == 2 do
    throw (IO.userError "duplicate identity")
  -- Move use sites, retaining both ordinal positions, the same declaration
  -- and the same physical lookup. Change both columns coherently.
  let x' := {z with written := {z.written with index := 0}, physical := x.physical}
  let z' := {x with written := {x.written with index := 2}, physical := z.physical}
  let sites := [x',y,z']
  let swapped := {l with sites, binding := {b with invariants := sites.map Site.written}}
  let other := if explicit then Scope.DeadlockId.absent else .explicit 3 true 0 4
  let policy := {l with binding := {b with deadlock := other}}
  let mut changes := [swapped,policy]
  if δ == 1 then
    let [a,c] := b.generated | throw (IO.userError "generated sites missing")
    unless a.field == 1 && c.field == 3 do throw (IO.userError "field offset")
    changes := {l with binding := {b with generated := [c,a]}} :: changes
  for k in changes do
    unless ordered k && SourceSem.Outcome.agrees g name k.binding &&
        !agrees g name k && !cross g call k do
      throw (IO.userError s!"undetected identity change in {id}")

#eval do
  inventory "die_hard" "die_hard" 1 false
  for (id,d,e) in [("dup00",0,false),("dup01",0,true),("dup10",1,false),("dup11",1,true)] do
    inventory id "probe" d e

end B1.Controls
