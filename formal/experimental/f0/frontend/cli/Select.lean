import Pilot
import V11Search
import V11Hint
import SymHint

/-! Untrusted proposals. The audit rejects a proof that imports this module. -/
namespace Select
open Lean
open F0.V11 (Certificate)

/-- The states that a replayed closure may hold, and that a search in Lean may visit. No request
    raises it. A larger model needs a proof that does not list its states. -/
def replayable : Nat := 2000

/-- Rough kernel seconds per millisecond of the interpreter. It only divides work. -/
def rate : Float := 0.03

def refuse {α} (reason : String) : IO α := do
  IO.FS.writeFile "refusal" reason
  throw (IO.userError reason)

def write (name : String) (j : Json) : IO Unit := IO.FS.writeFile name j.compress

/-- Write the packet, and a plan that only divides the kernel's work. -/
def finish (p : Report.Packet) (ms : Nat := 0) (more : List (String × Json) := []) : IO Unit := do
  write "packet.json" (toJson p)
  let plan : List (String × Json) := [("semantics",p.semantics), ("safe",p.failure.isNone),
    ("constrained",!p.scope.constraints.isEmpty), ("states",p.states), ("ms",ms)]
  write "plan.json" (.mkObj (plan ++ more))

/-- Slices of a closure: many enough to keep every core busy, none long enough to time out. The
    smallest of the trees at a depth has `(states + 1) / 2 ^ depth - 1` states. It is split only
    if that is more than a grain, because `table` names nothing below one. -/
partial def depthFor (states ms : Nat) (depth : Nat := 0) : Nat :=
  let seconds := ms.toFloat * rate
  let each := max 2.5 (min 8 (seconds / 48))
  if depth < 10 && seconds / (2 ^ depth).toFloat > each &&
      (states + 1) / 2 ^ depth - 1 > F0.V11.Fast.grain then
    depthFor states ms (depth + 1)
  else depth

/-- Milliseconds to look at `all` states, going by some of them. None if one of those is not
    clean. -/
def sample (p : F0.V11.Program) (states : Array F0.V11.V) (most : Nat := 40) : IO (Option Nat) := do
  let n := states.size
  let few := (List.range most).filterMap fun i => if i < n then states[i * n / min n most]? else none
  let start ← IO.monoMsNow
  for v in few do
    let .ok (_, none) := p.look v | return none
  return some (((← IO.monoMsNow) - start + 1) * n / max 1 few.length)

/-- The hints for `count` slices from `first`. A large closure gets them from several processes. -/
def slots (model : String) (depth first count : Nat) : IO Unit := do
  try discard <| F0.V11.Hint.writeSlots "graph.json" model depth first count
  catch e => refuse s!"no closure: {e}"

/-- Every closure and every trace leaves through here, so the cap holds for all of them. -/
def certify (scope : Report.Scope) (cert : Certificate) (ms : Nat) : IO Unit := do
  let n := cert.states.length
  if cert.failure.isNone && n > replayable then refuse "limit: state count"
  write "cert.json" cert.toJson
  let route := Report.route .replay scope cert.failure n
  let finish := fun ms more => finish ⟨cert.model,"v1.1","replay",scope,cert.failure,n⟩ ms
    (("route",toJson route.name) :: more)
  match route with
  | .whole | .spans | .spansC | .symbolic => finish ms []
  | .slots | .slotsC =>
    let depth := depthFor n ms
    -- One slice needs no process of its own for its hints.
    if depth == 0 then slots cert.model 0 0 1
    finish ms [("depth",toJson depth)]

/-- A certificate from outside. Its states may come in any order. Whether they
    are closed, or the trace real, is for the kernel to say. -/
def certificate (model : String) (most : Nat) (j : Json) : Except String Certificate := do
  let c ← Certificate.ofJson j
  unless c.model == model do throw "another model"
  if c.states.isEmpty then throw "no states"
  if c.states.length > most then throw "too many states"
  if c.failure.isSome then return c
  return { c with states := (c.states.foldl (·.insert · none) (∅ : F0.V11.Search.Seen)).keys }

/-- The trace in a report of the Rust engine, and the milliseconds to look at its states. Only
    its states are read. The last one is examined here, and whether the constraints admit them all.
    The kernel takes every step anyway. -/
def engine (g : Surface.Graph) (model path : String) (c : F0.V11.Context) :
    IO (Except String (Certificate × Nat)) := do
  try
    let tr ← F0.V11.engineTrace g model path
    unless c.constraints.isEmpty || c.passes tr do return .error "the constraints stop the trace"
    let v :: rest := tr | return .error "empty trace"
    let .ok (_, some f) := c.base.look v | return .error "the trace does not end in a failure"
    let some ms ← sample c.base rest.toArray 4 | return .error "the trace goes past a failure"
    return .ok (⟨model,some f,tr⟩, ms)
  catch e => return .error e.toString

/-- The states that the Rust engine kept, as a certificate. Nothing is explored, and only a
    sample is examined. A search tree must be in order. Slots work in any order. The set says
    whether constraints bounded it. One that disagrees with the source is dropped. -/
def reached (model : String) (scope : Report.Scope) (c : F0.V11.Context) (j : Json) :
    IO (Option (Certificate × Nat)) := do
  let .ok states := F0.V11.Hint.engineStates j | return none
  let held := (j.getObjVal? "certificate" >>= (·.getObjValAs? Bool "constrained")).toOption.getD false
  if held == c.constraints.isEmpty then return none
  if states.isEmpty || states.length > replayable then return none
  let states := if Report.route .replay scope none states.length == .whole
    then states.toArray.qsort fun v w => v.cmp w == .lt else states.toArray
  return (← sample c.base states).map (⟨model,none,states.toList⟩, ·)

/-- A certificate of `SymHint`, for the kernel to check. Neither `init` nor the model is run on
    concrete states, so the number of either does not matter. -/
def symbolic (scope : Report.Scope) (a : Report.Attempt) : IO Unit := do
  let files := ["graph.json", a.model, "hint_graph.json", a.hint, "sym.json"]
  try discard <| F0.V11.Sym.Make.main (files ++ a.options)
  catch e => refuse s!"no symbolic certificate: {e}"
  finish ⟨a.model,"v1.1","symbolic",scope,none,0⟩ 0
    [("route",toJson (Report.route .symbolic scope none 0).name)]

/-- **Transitional.** A v1.0.1 rule may prove a model that is past the cap and has no symbolic hint,
    and the packet says v1.0.1. No model of the corpus gets here. A lower limit that the user asks
    for does not lead here, so no model that v1.1 can replay gets a v1.0.1 claim. -/
def past (g : Surface.Graph) (model : String) (scope : Report.Scope) (limit : Nat) : IO Unit := do
  let rule := if limit < replayable then none
    else (F0.Canonical.read g model).toOption.bind Pilot.strategy
  match rule with
  | some s => finish ⟨model,"v1.0.1",s.name,scope,none,0⟩
  | none => refuse "limit: state count"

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
  let hint ← IO.ofExcept (Json.parse (← IO.FS.readFile "hint.json"))
  let found ← IO.ofExcept (Json.parse (← IO.FS.readFile "engine.json"))
  let attempt ← Report.attempt
  -- `readC` lists every start. A symbolic proof must not need that, so it is chosen before. A
  -- trace is worth it: a violation comes before any proof of safety.
  if let some a := attempt then
    if hint.isNull && Report.eligible model filters attempt then
      if (found.getObjVal? "trace").isOk then
        if let .ok c := F0.V11.readC g model then
          if let .ok (cert,ms) ← engine g model "engine.json" c then return ← certify scope cert ms
      return ← symbolic scope a
  let context := F0.V11.readC g model
  if !hint.isNull then
    let c ← match context with
      | .ok c => pure c
      | .error why => refuse s!"hint rejected: {F0.V11.Search.describe why}"
    let read ← if (hint.getObjVal? "trace").isOk then engine g model "hint.json" c
      -- Without a search there is no time to go by. Two milliseconds a state is typical.
      else pure ((certificate model replayable hint).map fun cert => (cert, 2 * cert.states.length))
    match read with
    | .ok (cert,ms) => return ← try certify scope cert ms
        catch _ => refuse "hint rejected: no proof"
    | .error why => refuse s!"hint rejected: {why}"
  -- The engine's own trace saves a search. If it is no trace, search. If the kernel finds that
  -- out, `check.py` asks again without it.
  if let .ok c := context then
    if (found.getObjVal? "trace").isOk then
      if let .ok (cert,ms) ← engine g model "engine.json" c then return ← certify scope cert ms
  let c ← match context with
    | .ok c => pure c
    | .error why => refuse s!"unsupported source: {F0.V11.Search.describe why}"
  -- The engine's state set saves a search too.
  if let some (cert,ms) ← reached model scope c found then return ← certify scope cert ms
  -- The engine passed the budget, so a search would pass it as well.
  if (found.getObjVal? "large").isOk then return ← past g model scope limit
  let start ← IO.monoMsNow
  match F0.V11.Search.explore c (min limit replayable) with
  | .closed vs => certify scope ⟨model,none,vs⟩ ((← IO.monoMsNow) - start)
  | .failed tr f _ => certify scope ⟨model,some f,tr⟩ 0
  | .gap why _ => refuse s!"unsupported: {F0.V11.Search.gapText why}"
  | .hidden _ => refuse "hidden: the constraints exclude a state that breaks an invariant"
  | .large _ => past g model scope limit

end Select
