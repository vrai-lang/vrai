import Pilot
import V11Search
import Restrict
import ConstraintSearch

/-! Untrusted proposals. The audit rejects a proof that imports this module. -/
namespace Select
open Lean
open F0.V11 (Certificate)

def refuse {α} (reason : String) : IO α := do
  IO.FS.writeFile "refusal" reason
  throw (IO.userError reason)

def write (name : String) (j : Json) : IO Unit := IO.FS.writeFile name j.compress

/-- Write the packet, and a plan that only divides the kernel's work. -/
def finish (p : Report.Packet) (ms : Nat := 0) : IO Unit := do
  write "packet.json" (toJson p)
  write "plan.json" (.mkObj [("semantics",p.semantics), ("safe",p.failure.isNone),
    ("projected",!p.scope.omitted.isEmpty), ("states",p.states), ("ms",ms)])

def certify (model : String) (scope : Report.Scope) (c : Certificate) (ms : Nat) : IO Unit := do
  write "cert.json" c.toJson
  finish ⟨model,"v1.1","replay",scope,c.failure,c.states.length⟩ ms

/-- A certificate from outside. Its states may come in any order. Whether they
    are closed, or the trace real, is for the kernel to say. -/
def hinted (model : String) (j : Json) : Except String Certificate := do
  let c ← Certificate.ofJson j
  unless c.model == model do throw "another model"
  if c.states.isEmpty then throw "no states"
  if c.states.length > 4096 then throw "too many states"
  if c.failure.isSome then return c
  return { c with states := (c.states.foldl (·.insert · none) (∅ : F0.V11.Search.Seen)).keys }

def constrained (model : String) (scope : Report.Scope) (limit : Nat) : IO Unit := do
  try F0.Constrained.propose model limit 16 catch e => refuse e.toString
  let w : F0.Constrained.Witness ← IO.ofExcept
    (Json.parse (← IO.FS.readFile "candidate.json") >>= fromJson?)
  finish ⟨model,F0.Constrained.policy,"replay",scope,w.failure,w.states.flatten.length⟩

def propose : IO Unit := do
  let g ← Report.input
  let model ← Report.model
  let (plan,filters) ← match F0.Constrained.prepare g model with
    | .ok r => pure r
    | .error why => refuse s!"unsupported source: {why}"
  let scope := Report.scope plan (Restrict.settings filters)
  write "scope.json" (toJson scope)
  if !scope.omitted.isEmpty && (← IO.FS.readFile "consent") != "yes" then
    refuse "projection consent required"
  let some limit := (← IO.FS.readFile "limit").toNat? | throw (IO.userError "missing budget")
  let hint ← IO.ofExcept (Json.parse (← IO.FS.readFile "hint.json"))
  if !filters.isEmpty then
    unless hint.isNull do refuse "hint rejected: the model has constraints"
    return ← constrained model scope limit
  if !hint.isNull then
    match hinted model hint with
    -- Without a search there is no time to go by. Two milliseconds a state is typical.
    | .ok c => return ← certify model scope c (2 * c.states.length)
    | .error why => refuse s!"hint rejected: {why}"
  let old := (F0.Canonical.read g model).toOption
  let symbolic := fun (s : Pilot.Strategy) =>
    finish ⟨model,"v1.0.1",s.name,scope,none,0⟩
  let program := F0.V11.read g model
  -- That a rule applies does not mean that the model is safe. Look for a
  -- short failure first. Finding none is no premise of the proof.
  if let some s := old.bind Pilot.fast then
    if let .ok p := program then
      if let .failed tr f _ := F0.V11.Search.explore p (min limit 16) then
        return ← certify model scope ⟨model,some f,tr⟩ 0
    return ← symbolic s
  let fallback := fun (reason : String) => match old.bind Pilot.strategy with
    | some s => symbolic s
    | none => refuse reason
  let p ← match program with
    | .ok p => pure p
    | .error why => return ← fallback s!"unsupported source: {F0.V11.Search.describe why}"
  let start ← IO.monoMsNow
  match F0.V11.Search.explore p limit with
  | .closed vs => certify model scope ⟨model,none,vs⟩ ((← IO.monoMsNow) - start)
  | .failed tr f _ => certify model scope ⟨model,some f,tr⟩ 0
  | .gap why _ => fallback s!"unsupported: {F0.V11.Search.gapText why}"
  | .large _ => fallback "limit: state count"

end Select
