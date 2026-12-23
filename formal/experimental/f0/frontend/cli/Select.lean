import Pilot
import V11Search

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
    ("constrained",!p.scope.constraints.isEmpty), ("states",p.states), ("ms",ms)])

def certify (model : String) (scope : Report.Scope) (c : Certificate) (ms : Nat) : IO Unit := do
  write "cert.json" c.toJson
  finish ⟨model,"v1.1","replay",scope,c.failure,c.states.length⟩ ms

/-- A certificate from outside. Its states may come in any order. Whether they
    are closed, or the trace real, is for the kernel to say. -/
def certificate (model : String) (j : Json) : Except String Certificate := do
  let c ← Certificate.ofJson j
  unless c.model == model do throw "another model"
  if c.states.isEmpty then throw "no states"
  if c.states.length > 4200 then throw "too many states"
  if c.failure.isSome then return c
  return { c with states := (c.states.foldl (·.insert · none) (∅ : F0.V11.Search.Seen)).keys }

/-- The trace in a report of the Rust engine. Only its states are read. -/
def engine (g : Surface.Graph) (model path : String) (c : F0.V11.Context) :
    IO (Except String Certificate) := do
  try
    let tr ← F0.V11.engineTrace g model path
    match F0.V11.Search.follow c tr with
    | .failed tr f _ => return .ok ⟨model,some f,tr⟩
    | .gap why _ => return .error (F0.V11.Search.gapText why)
    | _ => return .error "no failure"
  catch e => return .error e.toString

def propose : IO Unit := do
  let g ← Report.input
  let model ← Report.model
  let (plan,filters) ← match F0.V11.prepare g model with
    | .ok r => pure r
    | .error why => refuse s!"unsupported source: {why}"
  let scope := Report.scope plan filters
  write "scope.json" (toJson scope)
  if !scope.omitted.isEmpty && (← IO.FS.readFile "consent") != "yes" then
    refuse "projection consent required"
  let some limit := (← IO.FS.readFile "limit").toNat? | throw (IO.userError "missing budget")
  let context := F0.V11.readC g model
  let hint ← IO.ofExcept (Json.parse (← IO.FS.readFile "hint.json"))
  if !hint.isNull then
    let read ← if (hint.getObjVal? "trace").isOk then match context with
        | .ok c => engine g model "hint.json" c
        | .error why => pure (.error (F0.V11.Search.describe why))
      else pure (certificate model hint)
    match read with
    -- Without a search there is no time to go by. Two milliseconds a state is typical.
    | .ok c => return ← certify model scope c (2 * c.states.length)
    | .error why => refuse s!"hint rejected: {why}"
  -- The engine's own trace saves a search. If it can't be followed, search.
  if let .ok c := context then
    if (← IO.FS.readFile "engine.json") != "null" then
      if let .ok c ← engine g model "engine.json" c then return ← certify model scope c 0
  let old := (F0.Canonical.read g model).toOption
  let symbolic := fun (s : Pilot.Strategy) =>
    finish ⟨model,"v1.0.1",s.name,scope,none,0⟩
  -- That a rule applies does not mean that the model is safe. Look for a
  -- short failure first. Finding none is no premise of the proof.
  if let some s := old.bind Pilot.fast then
    if let .ok c := context then
      if let .failed tr f _ := F0.V11.Search.explore c (min limit 16) then
        return ← certify model scope ⟨model,some f,tr⟩ 0
    return ← symbolic s
  let fallback := fun (reason : String) => match old.bind Pilot.strategy with
    | some s => symbolic s
    | none => refuse reason
  let c ← match context with
    | .ok c => pure c
    | .error why => return ← fallback s!"unsupported source: {F0.V11.Search.describe why}"
  let start ← IO.monoMsNow
  match F0.V11.Search.explore c limit with
  | .closed vs => certify model scope ⟨model,none,vs⟩ ((← IO.monoMsNow) - start)
  | .failed tr f _ => certify model scope ⟨model,some f,tr⟩ 0
  | .gap why _ => fallback s!"unsupported: {F0.V11.Search.gapText why}"
  | .hidden _ => refuse "hidden: the constraints exclude a state that breaks an invariant"
  | .large _ => fallback "limit: state count"

end Select
