import Report
import V11Search
import V11Hint
import SymHint

/-! Untrusted proposals. The audit rejects a proof that imports this module. -/
namespace Select
open Lean
open F0.V11 (Certificate StepCertificate StepContext StepFailure V)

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
    ("constrained",!p.scope.constraints.isEmpty), ("steps",p.steps.isSome), ("states",p.states), ("ms",ms)]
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

/-- What a job is about, and what its claim covers. -/
structure Subject where
  graph : Surface.Graph
  model : String
  scope : Report.Scope
  context : F0.V11.Context
  /-- The step properties, if the claim covers them. -/
  steps : Option StepContext

def Subject.listing (s : Subject) : Option F0.V11.Listing := s.steps.bind (·.setting)

/-- Milliseconds to look at `all` states, going by some of them. None if one of those is not
    clean, or has a step that is not. -/
def sample (s : Subject) (states : Array V) (most : Nat := 40) : IO (Option Nat) := do
  let n := states.size
  let few := (List.range most).filterMap fun i => if i < n then states[i * n / min n most]? else none
  let start ← IO.monoMsNow
  for v in few do
    let .ok (_, none) := s.context.base.look v | return none
    if let some judge := s.steps then unless judge.heldAt v do return none
  return some (((← IO.monoMsNow) - start + 1) * n / max 1 few.length)

/-- The hints for `count` slices from `first`. A large closure gets them from several processes. -/
def slots (model : String) (depth first count : Nat) : IO Unit := do
  try discard <| F0.V11.Hint.writeSlots "graph.json" model depth first count
  catch e => refuse s!"no closure: {e}"

/-- Every closure leaves through here, so the cap holds for all of them. So does every trace to a failing
    state. A trace is no closure and has no cap. -/
def certify (scope : Report.Scope) (cert : Certificate) (ms : Nat)
    (steps : Option F0.V11.Listing := none) : IO Unit := do
  let n := cert.states.length
  if cert.failure.isNone && n > replayable then refuse "limit: state count"
  write "cert.json" cert.toJson
  let route := Report.route .replay scope steps.isSome cert.failure.isSome n
  let finish := fun ms more => finish ⟨cert.model,"v1.1","replay",scope,steps,cert.failure.map .state,n⟩ ms
    (("route",toJson route.name) :: more)
  match route with
  | .whole | .spans | .spansC | .edge | .symbolic => finish ms []
  | .slots | .slotsC =>
    let depth := depthFor n ms
    -- One slice needs no process of its own for its hints.
    if depth == 0 then slots cert.model 0 0 1
    finish ms [("depth",toJson depth)]

/-- A trace whose last step fails. It has a file and a statement of its own. -/
def certifyStep (s : Subject) (cert : StepCertificate) : IO Unit := do
  unless s.steps.isSome do refuse "a failing step without step properties"
  write "edge.json" cert.toJson
  finish ⟨s.model,"v1.1","replay",s.scope,s.listing,some (.step cert.failure),cert.states.length⟩ 0
    [("route",toJson Report.Route.edge.name)]

inductive Proposal where
  | states (cert : Certificate) (ms : Nat)
  | step (cert : StepCertificate)

def Proposal.certify (s : Subject) : Proposal → IO Unit
  | .states cert ms => Select.certify s.scope cert ms s.listing
  | .step cert => certifyStep s cert

/-- The failure of the last step of a trace, checked as the kernel will. -/
def lastStep (s : StepContext) (tr : List V) : Option StepFailure :=
  match tr with
  | w :: v :: _ => match s.judge ⟨v,w⟩ with
    | .ok (some f) => if F0.V11.brokenS s tr f then some f else none
    | _ => none
  | _ => none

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
    The kernel takes every step anyway.

    The engine judges a step before it looks at its target, so a last step that fails comes first, even
    if the target fails as well. The trace of a property that faults ends at the source, and then the
    target is one of its successors. What the report calls the failure is not read. So a failed
    refinement, which the engine reports as a step property too, is none here. -/
def engine (s : Subject) (path : String) : IO (Except String Proposal) := do
  try
    let c := s.context
    let tr ← F0.V11.engineTrace s.graph s.model path
    if let some f := s.steps.bind (lastStep · tr) then return .ok (.step ⟨s.model,f,tr⟩)
    unless c.constraints.isEmpty || c.passes tr do return .error "the constraints stop the trace"
    let v :: rest := tr | return .error "empty trace"
    let .ok (ws, failure) := c.base.look v | return .error "the trace does not end in a failure"
    let some f := failure
      | let found := s.steps.bind fun judge => ws.findSome? fun w =>
          (lastStep judge (w :: tr)).map fun f => StepCertificate.mk s.model f (w :: tr)
        return match found with
          | some cert => .ok (.step cert)
          | none => .error "the trace does not end in a failure"
    let some ms ← sample s rest.toArray 4 | return .error "the trace goes past a failure"
    return .ok (.states ⟨s.model,some f,tr⟩ ms)
  catch e => return .error e.toString

/-- The states that the Rust engine kept, as a certificate. Nothing is explored, and only a
    sample is examined. A search tree must be in order. Slots work in any order. The set says
    whether constraints bounded it. One that disagrees with the source is dropped. -/
def reached (s : Subject) (j : Json) : IO (Option Proposal) := do
  let .ok states := F0.V11.Hint.engineStates j | return none
  let held := (j.getObjVal? "certificate" >>= (·.getObjValAs? Bool "constrained")).toOption.getD false
  if held == s.context.constraints.isEmpty then return none
  if states.isEmpty || states.length > replayable then return none
  let states := if Report.route .replay s.scope s.steps.isSome false states.length == .whole
    then states.toArray.qsort fun v w => v.cmp w == .lt else states.toArray
  return (← sample s states).map (.states ⟨s.model,none,states.toList⟩ ·)

/-- What a search in Lean ends with. -/
inductive Found where
  | states (found : F0.V11.Search.Found)
  | step (trace : List V) (failure : StepFailure)
  /-- A property has no verdict on a step. -/
  | gap (why : SourceSem.Gap)

instance : Inhabited Found := ⟨.states default⟩

/-- `Search.bfs`, which also judges every step of a state before it goes on. A step to a state that breaks
    an invariant is passed over, because that state fails when its turn comes. -/
partial def bfs (s : StepContext) (limit : Nat) : List V → List V → F0.V11.Search.Seen → Found
  | [], [], seen => .states (.closed seen.keys)
  | [], next, seen => bfs s limit next.reverse [] seen
  | v :: rest, next, seen =>
    if seen.size > limit then .states (.large seen.size) else
    match s.context.base.look v with
    | .gap g => .states (.gap g v)
    | .fault => .states (.gap (.frame "look") v)
    | .ok (_, some f) => .states (.failed (F0.V11.Search.traceOf seen v) f seen.size)
    | .ok (ws, none) => match F0.V11.Search.sift s.context (some v) seen next ws with
      | .error found => .states found
      | .ok (next, seen') =>
        let bad := ws.findSome? fun w => match s.judge ⟨v,w⟩ with
          | .ok (some f) => if F0.V11.settles s.context ⟨v,w⟩ then
              some (.step (w :: F0.V11.Search.traceOf seen v) f) else none
          | .gap g => some (.gap g)
          | _ => none
        bad.getD (bfs s limit rest next seen')

def explore (s : Subject) (limit : Nat) : Found :=
  match s.steps with
  | none => .states (F0.V11.Search.explore s.context limit)
  | some judge => match F0.V11.Search.sift s.context none ∅ [] s.context.base.starts with
    | .ok ([], _) => .states (.gap (.frame "no start satisfies the constraints") default)
    | .ok (next, seen) => bfs judge limit next.reverse [] seen
    | .error found => .states found

/-- Whether the registry asks for a proof about the steps as well. Without this option the writer
    leaves the step properties alone, and the claim must list them as omitted. -/
def judges (a : Report.Attempt) : Bool := a.options.any (·.startsWith "edges=")

/-- A certificate of `SymHint`, for the kernel to check. Neither `init` nor the model is run on
    concrete states, so the number of either does not matter. `steps` are the step properties that it is
    about, and `scope` lists them as omitted if there are none. -/
def symbolic (scope : Report.Scope) (steps : Option F0.V11.Listing) (a : Report.Attempt) : IO Unit := do
  let files := ["graph.json", a.model, "hint_graph.json", a.hint, "sym.json"]
  try discard <| F0.V11.Sym.Make.main (files ++ a.options)
  catch e => refuse s!"no symbolic certificate: {e}"
  finish ⟨a.model,"v1.1","symbolic",scope,steps,none,0⟩ 0
    [("route",toJson (Report.route .symbolic scope steps.isSome false 0).name)]

/-- Settles what the claim covers, before any work on it. An omission needs consent. -/
def settle (scope : Report.Scope) : IO Unit := do
  write "scope.json" (toJson scope)
  if !scope.omitted.isEmpty && (← IO.FS.readFile "consent") != "yes" then
    refuse "projection consent required"

/-- A replay of what was supplied or found, or else a search. `narrower` is the same without the step
    properties, for a model on which one of them has no verdict. -/
def replay (s : Subject) (limit : Nat) (hint found : Json) (narrower : String → IO Unit) : IO Unit := do
  if !hint.isNull then
    let read ← if (hint.getObjVal? "trace").isOk then engine s "hint.json"
      else if (hint.getObjVal? "step").isOk then pure do
        let cert ← StepCertificate.ofJson hint
        unless cert.model == s.model do throw "another model"
        if cert.states.length > replayable then throw "too many states"
        return .step cert
      -- Without a search there is no time to go by. Two milliseconds a state is typical.
      else pure ((certificate s.model replayable hint).map fun cert => .states cert (2 * cert.states.length))
    match read with
    | .ok proposal => return ← try proposal.certify s
        catch _ => refuse "hint rejected: no proof"
    | .error why => refuse s!"hint rejected: {why}"
  -- The engine's own trace saves a search. If it is no trace, search. If the kernel finds that
  -- out, `check.py` asks again without it.
  if (found.getObjVal? "trace").isOk then
    if let .ok proposal ← engine s "engine.json" then return ← proposal.certify s
  -- The engine's state set saves a search too.
  if let some proposal ← reached s found then return ← proposal.certify s
  -- The engine passed the budget, so a search would pass it as well.
  if (found.getObjVal? "large").isOk then refuse "limit: state count"
  let start ← IO.monoMsNow
  match explore s (min limit replayable) with
  | .step tr f => certifyStep s ⟨s.model,f,tr⟩
  | .gap why => narrower (F0.V11.Search.gapText why)
  | .states (.closed vs) => certify s.scope ⟨s.model,none,vs⟩ ((← IO.monoMsNow) - start) s.listing
  | .states (.failed tr f _) => certify s.scope ⟨s.model,some f,tr⟩ 0 s.listing
  | .states (.gap why _) => refuse s!"unsupported: {F0.V11.Search.gapText why}"
  | .states (.hidden _) => refuse "hidden: the constraints exclude a state that breaks an invariant"
  | .states (.large _) => refuse "limit: state count"

def propose : IO Unit := do
  let g ← Report.input
  let model ← Report.model
  let (plan,filters) ← match F0.V11.prepare g model with
    | .ok r => pure r
    | .error why => refuse s!"unsupported source: {why}"
  let some limit := (← IO.FS.readFile "limit").toNat? | throw (IO.userError "missing budget")
  let hint ← IO.ofExcept (Json.parse (← IO.FS.readFile "hint.json"))
  let found ← IO.ofExcept (Json.parse (← IO.FS.readFile "engine.json"))
  let attempt ← Report.attempt
  let listing := (F0.V11.listing plan model).toOption.join
  let sets := listing.isSome
  let narrow := Report.scope plan filters false
  -- Loading can take long. Any claim below omits at least this much, so consent is asked for first, and
  -- a job that runs out of time still says what it was about.
  settle (Report.scope plan filters sets)
  -- `readC` lists every start. A symbolic proof must not need that, so it is chosen before. A
  -- trace is worth it: a violation comes before any proof of safety.
  if let some a := attempt then
    if hint.isNull && Report.eligible model filters attempt then
      if (found.getObjVal? "trace").isOk then
        let steps := if sets then (F0.V11.readS g model).toOption else none
        let scope := Report.scope plan filters steps.isSome
        if let .ok c := F0.V11.readC g model then
          let s : Subject := ⟨g,model,scope,c,steps⟩
          if let .ok proposal ← engine s "engine.json" then
            settle scope
            return ← proposal.certify s
      let steps := if judges a then listing else none
      let scope := Report.scope plan filters steps.isSome
      settle scope
      return ← symbolic scope steps a
  let c ← match F0.V11.readC g model with
    | .ok c => pure c
    | .error why =>
      let why := F0.V11.Search.describe why
      refuse (if hint.isNull then s!"unsupported source: {why}" else s!"hint rejected: {why}")
  let states : Subject := ⟨g,model,narrow,c,none⟩
  -- A claim that leaves the step properties out, and says so. Without consent there is none.
  let narrower (why : String) : IO Unit := do
    if (← IO.FS.readFile "consent") != "yes" then refuse s!"unsupported step property: {why}"
    settle narrow
    replay states limit hint found fun why => refuse s!"unsupported: {why}"
  if !sets then
    replay states limit hint found narrower
  else match F0.V11.readS g model with
    | .ok s =>
      replay ⟨g,model,Report.scope plan filters true,c,some s⟩ limit hint found narrower
    | .error why => narrower (F0.V11.Search.describe why)

end Select
