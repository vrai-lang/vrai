import Report
import V11RefineSearch
import V11TemporalSearch
import V11TemporalLinear
import V11FairRefineSearch
import V11BehaviorSearch
import V11PastSearch
import V11BranchSearch
import V11BranchWitness
import V11ProbSearch
import V11ConfinedSearch
import V11OrbitSearch
import V11Hint
import V11AssumeHint

/-! Untrusted proposals. The audit rejects a proof that imports this module. -/
namespace Select
open Lean
open F0.V11 (Certificate StepCertificate RefineCertificate StepContext StepFailure RefineContext RefineFailure TemporalContext Obligation Occurrence Loop V)

/-- The states that a replayed closure may hold, and that a search in Lean may visit, unless the request asks
    for more. -/
def replayable : Nat := 10000

/-- The states that a replayed closure may hold when the request asks for `limit`. A lower limit is one of the
    searches only: a set that is there already is no more work than usual. -/
def allowed (limit : Nat) : Nat := max replayable limit

/-- What the request asks for. -/
def budget : IO Nat := do
  let some limit := (← IO.FS.readFile "limit").toNat? | throw (IO.userError "missing budget")
  return limit

/-- Rough kernel seconds per millisecond of the interpreter. It only divides work. -/
def rate : Float := 0.03

def refuse {α} (reason : String) : IO α := do
  IO.FS.writeFile "refusal" reason
  throw (IO.userError reason)

def write (name : String) (j : Json) : IO Unit := IO.FS.writeFile name j.compress

/-- Settles what the claim covers, in the terms of the source. An omission needs consent. -/
def settle (scope : Report.Scope) : IO Unit := do
  let scope ← Report.settled scope
  write "scope.json" (toJson scope)
  if !scope.omitted.isEmpty && (← IO.FS.readFile "consent") != "yes" then
    refuse "projection consent required"

/-- The most states that a proof is searched for. It is measured for the search that looks at each of them many times,
    which fair requests and properties without a proof still have: a model with 305 passes here, and one with 1,236 takes
    all of the budget. It is no time, so that a busy host gives the same claim. -/
def searchable : Nat := 512

/-- Write the packet, and a plan that only divides the kernel's work. What a claim leaves open depends on its
    outcome, so its scope is settled here once more. -/
def finish (p : Report.Packet) (ms : Nat := 0) (more : List (String × Json) := []) : IO Unit := do
  settle p.scope
  let sourced ← Report.sourced p
  -- The dispatch reads the packet too, so the receipt goes in last.
  write "packet.json" (toJson sourced)
  let statement ← Report.statement
  sourced.fits statement
  write "packet.json" (toJson { sourced with receipt := ← Report.receipt statement })
  -- A claim that decides a property is about the steps and the requests as well, also if there are none. So is one by
  -- way of a normal form.
  let fair := p.fair.isSome
  let behavior := p.behavior.isSome
  let judged := p.temporal.isSome || p.past.isSome || p.branching.isSome || p.chances.isSome || p.confined.isSome ||
    fair || behavior
  let composed := (← Report.composed).isSome
  let holding := if p.failure.isSome then [] else
    (((p.temporal.map (·.properties)).or (p.behavior.map (·.properties))).getD []).filterMap fun e => if e.left then none else some (F0.V11.occurrenceKey e.at_)
  -- A claim about the past has both kinds of property in one list.
  let said := if p.failure.isSome then [] else ((p.past.map (·.properties)).getD []).filter (!·.entry.left)
  let places := fun (es : List Report.Recalled) => es.map (F0.V11.occurrenceKey ·.entry.at_)
  let holding := holding ++ places (said.filter (·.asks.isNone))
  let recalled := places (said.filter (·.asks.isSome))
  -- So has one about branching time, with three. Only there may one be decided because it fails.
  let decided := ((p.branching.map (·.properties)).getD []).filter (!·.entry.left)
  let ones := fun (kind : Option Report.Asks → Bool) =>
    (decided.filter fun e => kind e.asks).map (F0.V11.occurrenceKey ·.entry.at_)
  let holding := holding ++ ones (·.isNone)
  let recalled := recalled ++ ones (· matches some (.timed _))
  let forks := ones (· matches some .branching)
  -- A claim about chances has no other kind, and one of those may be decided because it fails too.
  let odds := (((p.chances.map (·.properties)).getD []).filter (!·.entry.left)).map (F0.V11.occurrenceKey ·.entry.at_)
  let within := if p.failure.isSome then [] else
    ((p.confined.map (·.properties)).getD []).filterMap fun e => if e.left then none else some (F0.V11.occurrenceKey e.at_)
  let keeping := if p.failure.isSome then [] else
    (((p.fair.map (·.owed)).or (p.behavior.map (·.owed))).getD []).filterMap fun (k, o, left) =>
      if left || !o.judged then none else some (F0.V11.occurrenceKey k)
  let plan : List (String × Json) := [("semantics",p.semantics),
    -- Whether the evidence is a closure. It is one too if a property of branching time or about chances fails.
    ("safe",p.failure.isNone || p.branching.isSome || p.chances.isSome),
    ("constrained",!p.scope.constraints.isEmpty), ("steps",p.steps.isSome || p.refinements.isSome || judged || composed),
    ("listedSteps",p.steps.isSome), ("maps",p.refinements.isSome || judged || composed),
    ("continuation",sourced.continuation.isSome), ("temporal",p.temporal.isSome), ("holding",toJson holding),
    ("past",p.past.isSome), ("recalled",toJson recalled),
    ("branching",p.branching.isSome), ("forks",toJson forks), ("forked",p.branching.isSome && p.failure.isSome),
    ("chances",p.chances.isSome), ("odds",toJson odds), ("unlikely",p.chances.isSome && p.failure.isSome),
    ("confined",p.confined.isSome), ("within",toJson within),
    ("responsePieces",!within.isEmpty && p.states > searchable),
    ("fair",fair), ("behavior",behavior), ("keeping",toJson keeping),
    ("fairPieces",!keeping.isEmpty && p.states > searchable),
    ("composed",composed), ("imported",p.imports.isSome), ("ranking",p.ranking.isSome), ("states",p.states), ("ms",ms)]
  write "plan.json" (.mkObj (plan ++ more))

/-- Slices of a closure: many enough to keep every core busy, none long enough to time out. The
    smallest of the trees at a depth has `(states + 1) / 2 ^ depth - 1` states. It is split only
    if that is more than the table's grain. The table can split the proofs further inside each file. -/
partial def depthFor (states ms : Nat) (depth : Nat := 0) (grain : Nat := F0.V11.Fast.grain) : Nat :=
  let seconds := ms.toFloat * rate
  let each := max 2.5 (min 8 (seconds / 48))
  if depth < 10 && seconds / (2 ^ depth).toFloat > each &&
      (states + 1) / 2 ^ depth - 1 > grain then
    depthFor states ms (depth + 1) grain
  else depth

/-- What a job is about, and what its claim covers. -/
structure Subject where
  graph : Surface.Graph
  model : String
  plan : F0.Loading.Plan
  filters : List F0.V11.Filter
  context : F0.V11.Context
  /-- The steps, if the claim is about them: for step properties, for `refines`, or for both. -/
  steps : Option StepContext
  /-- Every request of `refines` and what the judged ones run, if the claim has them. Then `steps` is not
      none. -/
  maps : Option (RefineContext × List Obligation) := none
  /-- The effects that the source binds, and the copies of its generic functions. With either of them `graph` is its
      normal form. -/
  handlers : Option (List F0.V11.Handle.Binding) := none
  generics : Option Report.Generics := none
  /-- What the claim says of the properties, if it decides one. Then `steps` and `maps` are there too. -/
  judged : Option Report.Judged := none
  /-- The same if it decides one about the past or a deadline. Then `judged` is none. -/
  recalling : Option Report.Recalling := none
  /-- The same if it decides one of branching time. Then the two before are none. -/
  forking : Option Report.Forking := none
  /-- The same if it decides one about chances. Then the three before are none. -/
  chancing : Option Report.Chancing := none
  /-- The same if it decides one within constraints. Then the ones before are none. -/
  confining : Option Report.Confining := none
  /-- The same of the requests whose specs state a fairness. Then `steps` and `maps` are there too. -/
  fair : Option Report.Fairly := none
  /-- The same by the one reading of the fairness, for a source whose claim goes by that. Then the two before are none. -/
  behaving : Option Report.Behaving := none
  /-- The behavior on which one of them fails, or what else shows it, by name. -/
  lasso : Option Json := none

def Subject.listing (s : Subject) : Option F0.V11.Listing := s.steps.bind (·.setting)

/-- What a claim with this outcome covers. -/
def Subject.scope (s : Subject) (failure : Option Report.Fault) : Report.Scope :=
  if let (some (_, asked), some f) := (s.maps, s.forking) then Report.scopeW s.plan s.filters asked f else
  if let (some (_, asked), some c) := (s.maps, s.chancing) then Report.scopeD s.plan s.filters asked c else
  if let (some (_, asked), some r) := (s.maps, s.recalling) then Report.scopeP s.plan s.filters asked r else
  if let (some (_, asked), some r) := (s.maps, s.confining) then Report.scopeC s.plan s.filters asked r else
  match s.maps, s.behaving, s.fair, s.judged with
  | none, _, _, _ => Report.scope s.plan s.filters s.steps.isSome
  | some (_, asked), some b, _, _ => Report.scopeB s.plan s.filters asked b
  | some (_, asked), none, some f, _ => Report.scopeF s.plan s.filters asked f
  | some (_, asked), none, none, none => Report.scopeOf s.plan s.filters asked failure
  | some (_, asked), none, none, some j => Report.scopeT s.plan s.filters asked j

def Subject.packet (s : Subject) (failure : Option Report.Fault) (states : Nat) : IO Report.Packet := do
  let temporal ← s.judged.mapM (Report.temporal · s.lasso)
  let past ← s.recalling.mapM (Report.past · s.lasso)
  let branching ← s.forking.mapM (Report.branching · s.lasso)
  let chances ← s.chancing.mapM (Report.chances · s.lasso)
  let confined ← s.confining.mapM (Report.confinement · s.lasso)
  let asked := s.maps.map (·.2)
  let fair ← s.fair.mapM (Report.fair · (asked.getD []) s.lasso)
  let behavior ← s.behaving.mapM (Report.behavior · (asked.getD []) s.lasso)
  let decided := (s.fair.map (·.out)).or (s.behaving.map (·.out.below))
  return { receipt := ⟨"",""⟩, model := s.model, semantics := "v1.1", strategy := "replay", scope := s.scope failure,
           handlers := s.handlers, generics := s.generics, steps := s.listing,
           -- Every request holds beside a property of branching time or about chances that fails.
           refinements := Report.refinements asked (if s.forking.isSome || s.chancing.isSome then none else failure) decided,
           temporal, past, branching, chances, confined, fair, imports := ← Report.imports, behavior, failure, states }

/-- Milliseconds to look at `all` states, going by some of them. None if one of those is not
    clean, or has a step that is not. A target may be any state, so every one is looked at. -/
def sample (s : Subject) (states : Array V) (most : Nat := 40) : IO (Option Nat) := do
  let n := states.size
  let few := (List.range most).filterMap fun i => if i < n then states[i * n / min n most]? else none
  let start ← IO.monoMsNow
  for v in few do
    let .ok (_, none) := s.context.base.look v | return none
    if let some judge := s.steps then unless judge.heldAt v do return none
    if let some (maps, _) := s.maps then unless F0.V11.goodR maps .leaf v do return none
  return some (((← IO.monoMsNow) - start + 1) * n / max 1 few.length)

/-- Propose a single table of ways to jointly fair loops. Absence of a
    witness leaves the safety certificate and the original omission intact. -/
def continueFairly (scope : Report.Scope) (states : List V) : IO (List (Nat × Nat)) := do
  let some (_, c) ← Report.standalone scope | return []
  if (← IO.FS.readFile "plain") == "yes" then return []
  write "continuation.begun" (toJson true)
  let some space := F0.V11.Search.Linear.spaceOf c states | return []
  let some ways := F0.V11.Search.Linear.waysOf c space | return []
  write "continuation.json" (ways.toJson F0.V11.Way.toJson)
  -- Positions in the closure and lengths for scheduling reductions only.
  return states.zipIdx.filterMap fun (v, i) => match ways.find v with
    | some (.loop l) => some (i, l.states.length)
    | _ => none

/-- The hints for `count` slices from `first`. A large closure gets them from several processes. -/
def slots (depth first count : Nat) : IO Unit := do
  try
    -- Only the first writer needs the initial states for starts.json.
    -- The others use the same program and constraints for transitions.
    -- Bound still checks the source load and Verify checks every start.
    let c ← if first == 0 then Report.context else do
      let .ok c := F0.V11.Loads.readCR (fun _ _ => .done [.bool false] false) (← Report.input) (← Report.model)
        | throw (IO.userError "the model has no meaning")
      pure { c with base.starts := [] }
    F0.V11.Hint.writeSlotsOf c depth first count
  catch e => refuse s!"no closure: {e}"

/-- For a failure at a start, partition a large first choice of init. The numbers
only divide the work. The kernel checks every piece and finds the start again. -/
def startPieces (s : Subject) (cert : Certificate) : Option Json := do
  let [v] := cert.states | none
  guard (cert.failure.isSome && s.steps.isNone && s.maps.isNone && s.context.constraints.isEmpty)
  let p := s.context.base
  guard (p.starts.length > replayable)
  let (_, c) ← (F0.V11.Loads.choiceOf s.graph s.model p).toOption
  let mut parts := #[]
  let mut size := 0
  let mut count := 0
  let mut witness := false
  let mut found := false
  for x in c.values do
    let .done vs false := c.run p.prog [x] | none
    if !found && F0.V11.mem v vs then
      witness := true
      found := true
    size := size + vs.length
    count := count + 1
    -- Aim for about a thousand starts per kernel reduction.
    if size >= 1024 then
      parts := parts.push (count, witness)
      size := 0
      count := 0
      witness := false
  if count > 0 then parts := parts.push (count, witness)
  guard found
  pure (toJson parts)

/-- Cut a large initializer at the first choice. Each piece records the
number of alternatives and the number of starts they produce. Only use
the existing literal for the raw output when compaction removed nothing. -/
def loadPieces (s : Subject) : Option Json := do
  let p := s.context.base
  guard (s.listing.isSome && p.starts.length > 1024)
  let (_, c) ← (F0.V11.Loads.choiceOf s.graph s.model p).toOption
  let mut parts := #[]
  let mut size := 0
  let mut count := 0
  let mut total := 0
  for x in c.values do
    let .done vs false := c.run p.prog [x] | none
    size := size + vs.length
    count := count + 1
    if size >= 512 then
      parts := parts.push (count, size)
      total := total + size
      size := 0
      count := 0
  if count > 0 then parts := parts.push (count, size)
  guard (total + size == p.starts.length && parts.size > 1)
  pure (toJson parts)

/-- Every closure leaves through here, so the cap holds for all of them. So does every trace to a failing
    state. A trace is no closure and has no cap. -/
def certify (s : Subject) (cert : Certificate) (ms : Nat) (layeredBehavior := false)
    (suffixCandidates : List (Occurrence × Json) := []) : IO Unit := do
  let n := cert.states.length
  if cert.failure.isNone && n > allowed (← budget) then refuse "limit: state count"
  write "cert.json" cert.toJson
  let packet ← s.packet (((s.forking.bind (·.failure)).or (s.chancing.bind (·.failure))).or (cert.failure.map .state)) n
  let route := Report.route .replay packet.scope s.steps.isSome cert.failure.isSome n (s.fair.isSome || s.behaving.isSome)
  let loops ← if packet.failure.isNone && (route matches .whole | .slots) then
    continueFairly packet.scope cert.states else pure []
  let finish := fun more => finish packet ms (("route",toJson route.name) :: more)
  match route with
  | .whole =>
    -- Only hints for dividing replay. Keep the products and actual paths in temporal.json.
    let suffixes := suffixCandidates.filter fun (_, p) => (p.getObjVal? "suffixes").isOk
    let suffixKeys := suffixes.map fun (k, _) => F0.V11.occurrenceKey k
    let loopSizes := suffixes.flatMap fun (_, p) =>
      let ways := ((p.getObjVal? "ways").bind Json.getArr?).toOption.getD #[]
      ways.toList.zipIdx.filterMap fun (row, i) => do
        let loop ← (row.getArrVal? 1).toOption
        let states ← ((loop.getObjVal? "states").bind Json.getArr?).toOption
        guard (states.size > 1)
        return (i, states.size)
    let parts := (startPieces s cert).toList.map fun pieces => ("starts", pieces)
    let parts := if s.behaving.isSome then
      ("suffixKeys", toJson suffixKeys) :: ("loopSizes", toJson loopSizes) :: parts else parts
    finish (("layeredBehavior", toJson layeredBehavior) :: parts)
  | .spans | .spansC | .edge | .map | .lasso | .miss | .exit | .round | .clause | .orbit | .symbolic => finish []
  | .slots | .slotsC =>
    -- A constrained state can have many expensive excluded successors.
    -- With no other checks sharing its slices, tablec and slicec_each
    -- can split all the way down to the leaves of the named table.
    let grain := if (route matches .slotsC) && s.steps.isNone && s.maps.isNone then
      F0.V11.Fast.perState.batch else F0.V11.Fast.grain
    let depth := depthFor n ms (grain := grain)
    -- One slice needs no process of its own for its hints.
    if depth == 0 then slots 0 0 1
    let more := ("depth", toJson depth) :: if loops.isEmpty then [] else [("loopSizes", toJson loops)]
    if depth > 0 then
      if let some cuts := loadPieces s then
        -- The proof reads the choice from the source graph itself.
        if (← Report.composed).isNone then return ← finish (("loads", cuts) :: more)
    finish more

/-- A trace whose last step fails. It has a file and a statement of its own. -/
def certifyStep (s : Subject) (cert : StepCertificate) : IO Unit := do
  unless s.listing.isSome do refuse "a failing step without step properties"
  write "edge.json" cert.toJson
  finish (← s.packet (some (.step cert.failure)) cert.states.length) 0 [("route",toJson Report.Route.edge.name)]

/-- A trace that ends where a request of `refines` fails. So has this. -/
def certifyMap (s : Subject) (cert : RefineCertificate) : IO Unit := do
  unless s.maps.isSome do refuse "a failing request without requests"
  write "map.json" cert.toJson
  finish (← s.packet (some (.map cert.failure)) cert.states.length) 0 [("route",toJson Report.Route.map.name)]

/-- What a file has for some `properties` or `requests`, by their places. -/
def forPlaces (s : Subject) (field : String) (all : List (Occurrence × List (String × Json)))
    (views : Option Certificate := none) : Json :=
  let header := match views with
    | none => Json.mkObj [("policy",F0.V11.policy), ("model",s.model)]
    | some cert => cert.toJson
  header.setObjVal! field (.mkObj (all.map fun (k, more) => (F0.V11.occurrenceKey k, .mkObj more)))

/-- A fair behavior on which a property fails. `s` has the claim about it. False if it cannot be reported by name. -/
def certifyLasso (s : Subject) (k : Occurrence) (l : Loop V) (views : Option Certificate := none) : IO Bool := do
  let .ok named := F0.V11.lassoReport s.graph s.model l | return false
  write "lasso.json" (forPlaces s "properties" [(k,[("lasso",l.toJson)])] views)
  finish (← { s with lasso := some named }.packet (some (.property k)) l.states.length) 0
    [("route",toJson Report.Route.lasso.name), ("viewClosure",toJson views.isSome)]
  return true

/-- The same for a property of the past or a deadline, with the place where it fails. -/
def certifyMiss (s : Subject) (k : Occurrence) (l : Loop V) (x : F0.V11.Miss) : IO Bool := do
  let .ok named := F0.V11.lassoReport s.graph s.model l | return false
  write "miss.json" (forPlaces s "properties" [(k,[("broken",F0.V11.missJson l x)])])
  finish (← { s with lasso := some named }.packet (some (.property k)) l.states.length) 0 [("route",toJson Report.Route.miss.name)]
  return true

/-- A property that fails within constraints or on the way out of them. `s` has the claim about it. False if what it fails on
    cannot be reported by name. -/
def certifyWithin (s : Subject) : IO Bool := do
  let some r := s.confining | return false
  let .ok named := Report.shownBy (F0.V11.lassoReport s.graph s.model) r.out | return false
  let finish := fun (k : Occurrence) (name : String) (kind : String × Json) (states : Nat) (route : Report.Route) => do
    write name (forPlaces s "properties" [(k,[kind])])
    finish (← { s with lasso := named }.packet (some (.property k)) states) 0 [("route",toJson route.name)]
    return true
  match r.out with
  | .broken k tr => finish k "exit.json" ("trace",F0.V11.traceJson tr) tr.length .exit
  | .refuted k l => finish k "round.json" ("lasso",l.toJson) l.states.length .round
  | _ => return false

/-- The same for a clause of the fairness that a request asks for. -/
def certifyClause (s : Subject) (k : Occurrence) (i : Nat) (l : Loop V) (views : Option Certificate := none) : IO Bool := do
  let .ok named := F0.V11.lassoReport s.graph s.model l | return false
  write "clause.json" (forPlaces s "requests" [(k,[("lasso",l.toJson), ("clause",i)])] views)
  finish (← { s with lasso := some named }.packet (some (.clause k i)) l.states.length) 0
    [("route",toJson Report.Route.clause.name), ("viewClosure",toJson views.isSome)]
  return true

inductive Proposal where
  | states (cert : Certificate) (ms : Nat)
  | step (cert : StepCertificate)
  | map (cert : RefineCertificate)

def Proposal.certify (s : Subject) : Proposal → IO Unit
  | .states cert ms => Select.certify s cert ms
  | .step cert => certifyStep s cert
  | .map cert => certifyMap s cert

/-- The failure of the last step of a trace, checked as the kernel will. -/
def lastStep (s : StepContext) (tr : List V) : Option StepFailure :=
  match tr with
  | w :: v :: _ => match s.judge ⟨v,w⟩ with
    | .ok (some f) => if F0.V11.brokenS s tr f then some f else none
    | _ => none
  | _ => none

/-- The request that fails at the end of a trace, checked as the kernel will. -/
def lastMap (c : RefineContext) (tr : List V) : Option RefineFailure :=
  let found := match tr with
    | [v] => match c.opens v with | .ok k => k.map RefineFailure.start | _ => none
    | w :: v :: _ => match c.moves ⟨v,w⟩ with | .ok k => k.map RefineFailure.step | _ => none
    | [] => none
  found.filter (F0.V11.brokenR c tr)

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
    target is one of its successors. A request of `refines` comes after both, as in `Search.siftR`: it is judged
    only if the target is sound. Then the constraints may exclude the target. What the report calls the
    failure is not read. -/
def engine (s : Subject) (path : String) : IO (Except String Proposal) := do
  try
    let c := s.context
    let tr ← F0.V11.engineTrace s.graph s.model path
    if let some f := s.steps.bind (lastStep · tr) then return .ok (.step ⟨s.model,f,tr⟩)
    if tr.head?.any c.base.sound then
      if let some f := s.maps.bind (lastMap ·.1 tr) then return .ok (.map ⟨s.model,f,tr⟩)
    unless c.constraints.isEmpty || c.passes tr do return .error "the constraints stop the trace"
    let v :: rest := tr | return .error "empty trace"
    let .ok (ws, failure) := c.base.look v | return .error "the trace does not end in a failure"
    let some f := failure
      | let found := s.steps.bind fun judge => ws.findSome? fun w =>
          (lastStep judge (w :: tr)).map fun f => StepCertificate.mk s.model f (w :: tr)
        return match found with
          | some cert => .ok (.step cert)
          | none => .error "the trace does not end in a failure"
    -- A state that fails needs no word on the requests before it.
    let some ms ← sample { s with maps := none } rest.toArray 4 | return .error "the trace goes past a failure"
    return .ok (.states ⟨s.model,some f,tr⟩ ms)
  catch e => return .error e.toString

/-- The states that the Rust engine kept, as a certificate. Nothing is explored, and only a
    sample is examined. A search tree must be in order. Slots work in any order. The set says
    whether constraints bounded it. One that disagrees with the source is dropped. -/
def reached (s : Subject) (j : Json) : IO (Option Proposal) := do
  let .ok states := F0.V11.Hint.engineStates s.graph s.model j | return none
  let held := (j.getObjVal? "certificate" >>= (·.getObjValAs? Bool "constrained")).toOption.getD false
  if held == s.context.constraints.isEmpty then return none
  if states.isEmpty || states.length > allowed (← budget) then return none
  let states := if Report.route .replay (s.scope none) s.steps.isSome false states.length == .whole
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

/-- A symbolic proof, for the kernel to check. `check.py` gets its certificate from the compiled `SymHint` after
    this, by the route in the plan. Neither `init` nor the model is run on concrete states, so the number of either does
    not matter. `steps` are the step properties that it is
    about, and `scope` lists them as omitted if there are none. `asked` has every request of `refines` if it is
    about those, and else `scope` leaves all of them open. -/
def symbolic (scope : Report.Scope) (steps : Option F0.V11.Listing) (asked : Option (List Obligation))
    (model : String) (ranking : Option Report.Ranks := none) (past : Option Report.Past := none) : IO Unit := do
  finish { receipt := ⟨"",""⟩, model, semantics := "v1.1", strategy := "symbolic", scope, handlers := none,
           generics := none, steps, refinements := Report.refinements asked none, ranking, past, failure := none, states := 0 } 0
    [("route",toJson (Report.route .symbolic scope steps.isSome false 0).name),
     -- Where the writers find what the claim is about, by its place in the model.
     ("edges",toJson (steps.map (·.position))), ("requests",toJson ((asked.bind (·.head?)).map (·.request.at_.position))),
     ("rank",toJson (ranking.map (·.source.index)))]

/-- The claim of a proof by induction, which the source alone decides and the audit reads from it again: one ranking if
    there is one that can be read, and else the states, the step properties, and the requests if all can be judged. -/
def induct (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (listing : Option F0.V11.Listing) : IO Unit := do
  -- The claim says no more than the proposer found. Without its word the source alone decides.
  let said ← Report.covers
  let ranked := match said with
    | none => Report.ranks plan model
    | some c => c.ranking.bind (Report.rankAt plan model)
  let listing := if said.any (!·.steps) then none else listing
  if let some r := ranked then
    let scope := Report.scopeK plan filters r
    settle scope
    return ← symbolic scope none none model (some r)
  let asked := if plan.pending.isEmpty || said.any (!·.requests) then none else
    match F0.V11.placed g model .finite with
    | .ok xs => if Report.judgeable (xs.map (·.1)) then some (xs.map (·.1)) else none
    | .error _ => none
  let scope := match asked with
    | some os => Report.scopeOf plan filters os none
    | none => Report.scope plan filters listing.isSome
  settle scope
  symbolic scope listing asked model

/-- What a search in Lean with the requests ends with. If one of them has no verdict on a state or a step,
    the states and the step properties may still fail later. No claim calls the model safe then, not even
    one that leaves that request open. -/
def searchMaps (s : Subject) (maps : RefineContext) (limit : Nat) : IO (Found ⊕ RefineCertificate) := do
  match F0.V11.Search.exploreR maps limit with
  | .closed vs => return .inl (.states (.closed vs))
  | .state tr f => return .inl (.states (.failed tr f tr.length))
  | .property tr f => return .inl (.step tr f)
  | .refinement tr f => return .inr ⟨s.model,f,tr⟩
  | .hidden tr => return .inl (.states (.hidden tr))
  | .large n => return .inl (.states (.large n))
  | .gap why => match explore s limit with
    | .states (.closed _) =>
      refuse s!"unsupported refinement: {if why == "refinement faults" then "a map or a spec faults" else why}"
    | found => return .inl found

/-- A replay of what was supplied or found, or else a search. `narrower` is the same without the step
    properties, for a model on which one of them has no verdict. -/
def replay (s : Subject) (limit : Nat) (hint found : Json) (untried : String) (narrower : String → IO Unit) : IO Unit := do
  let most := allowed limit
  if !hint.isNull then
    let read ← if (hint.getObjVal? "trace").isOk then engine s "hint.json"
      else if (hint.getObjVal? "step").isOk then pure do
        let cert ← StepCertificate.ofJson hint
        unless cert.model == s.model do throw "another model"
        if cert.states.length > most then throw "too many states"
        return .step cert
      else if (hint.getObjVal? "refinement").isOk then pure do
        let cert ← RefineCertificate.ofJson hint
        unless cert.model == s.model do throw "another model"
        if cert.states.length > most then throw "too many states"
        return .map cert
      -- Without a search there is no time to go by. Two milliseconds a state is typical.
      else pure ((certificate s.model most hint).map fun cert => .states cert (2 * cert.states.length))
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
  if (found.getObjVal? "large").isOk then refuse untried
  let start ← IO.monoMsNow
  let ended ← match s.maps with
    | none => pure (.inl (explore s limit))
    | some (maps, _) => searchMaps s maps limit
  match ended with
  | .inr cert => certifyMap s cert
  | .inl (.step tr f) => certifyStep s ⟨s.model,f,tr⟩
  | .inl (.gap why) => narrower (F0.V11.Search.gapText why)
  | .inl (.states (.closed vs)) => certify s ⟨s.model,none,vs⟩ ((← IO.monoMsNow) - start)
  | .inl (.states (.failed tr f _)) => certify s ⟨s.model,some f,tr⟩ 0
  | .inl (.states (.gap why _)) => refuse s!"unsupported: {F0.V11.Search.gapText why}"
  | .inl (.states (.hidden _)) => refuse "hidden: the constraints exclude a state that breaks an invariant"
  | .inl (.states (.large _)) => refuse untried

/-- What the engine says of the properties, which only chooses what to attempt: a word for each of them in the order
    of the source, and the lasso of the first that fails, with its place there. -/
structure Said where
  answers : List String
  lasso : Option (Nat × Json)

def said (found : Json) : Option Said := do
  let j ← (found.getObjVal? "temporal").toOption
  let answers ← (j.getObjValAs? (List String) "answers").toOption
  let lasso := do
    let l ← (j.getObjVal? "lasso").toOption
    pure ((← (l.getObjValAs? Nat "index").toOption),l)
  pure ⟨answers,lasso⟩

/-- The same of each request whose spec states a fairness, in the order of the source. -/
def saidFairly (found : Json) : List String := (found.getObjValAs? (List String) "fair").toOption.getD []

/-- The least that any claim by a state set or a trace leaves open: at best it decides every request, and every
    property if the engine has a word on them (`words`). With a word on the fair requests (`fair`) it can cover the
    fairness as well. The standings need a load, and this does not. -/
def least (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (sets words fair : Bool) : IO Report.Scope := do
  let asked : List Obligation ← if plan.pending.isEmpty then pure [] else match F0.V11.requests g model with
    | .ok qs => pure (qs.map (⟨·,.selected⟩))
    | .error why => refuse s!"unsupported source: {why}"
  if fair then
    if let .ok qs := F0.V11.queries plan then
      let ks := qs.map (·.at_)
      let owed := asked.map fun o => (o.request.at_,F0.V11.Owed.selected [])
      return Report.scopeF plan filters asked ⟨⟨owed,[],[]⟩,ks.map (·,.selected []),
        .holds (if words then ks else []) (owed.map (·.1))⟩
  if words then
    if let .ok (q :: qs) := F0.V11.queries plan then
      let ks := (q :: qs).map (·.at_)
      return Report.scopeT plan filters asked ⟨ks.map (·,.selected []),.holds ks⟩
  if plan.pending.isEmpty then return Report.scope plan filters sets
  return Report.scopeOf plan filters asked none

/-- The most arcs of a product with a property. It is measured for the check of a whole product in one piece, which only
    a claim by the one reading of the fairness still has: a proof of 1,002 arcs takes 38 CPU seconds and 5.2 of the 8 GB
    here, and one of 3,800 runs out of memory. The claim without the property is there either way. -/
def arcs : Nat := 1250

/-- The attempt log can explain a fallback even when the older proof succeeds.
    This note is outside the evidence. Failure to write it must not stop replay. -/
private def selectionNote {α : Type} [ToJson α] (why : String) (entries : List (Occurrence × α)) : IO Unit := do
  try
    let properties := entries.map fun (k, standing) => Json.mkObj
      [("position", toJson k.position), ("index", toJson k.index), ("standing", toJson standing)]
    write "selection.json" (.mkObj [("why", toJson why), ("properties", toJson properties)])
  catch _ => pure ()

private def skipped {α : Type} [ToJson α] (why : String) (entries : List (Occurrence × α)) : IO Bool := do
  selectionNote why entries
  return false

private def noSearch (n : Nat) : String :=
  if n == 0 then "no state set available for temporal search"
  else s!"temporal search needs at most {searchable} states, got {n}"

/-- Give the source form behind an unsupported occurrence. This note is never
    used to select a statement or to decide a property. -/
private def unread (plan : F0.Loading.Plan) (model why : String) (ks : List Occurrence)
    (steps := true) : String := Id.run do
  if ks.isEmpty then return why
  let .ok qs := F0.V11.queries plan | return why
  let .ok (env, defs, owner) := F0.V11.scene plan model | return why
  let some state := F0.V11.declAt env owner | return why
  let mut notes := [why]
  for q in qs do
    unless ks.contains q.at_ do continue
    let where_ := s!"properties@{q.at_.position}[{q.at_.index}]"
    let body := match q.written with
      | .mk (.path p) _ => ((F0.V11.formulaAt env "Temporal" p).map Prod.snd).getD q.written
      | e => e
    let body := match body with
      | .mk (.within _ (.mk [] e _)) _ => e
      | e => e
    match body with
    | .mk (.path p) _ =>
      if (F0.V11.formulaAt env "Fairness" p).isSome then
        notes := s!"{where_} names a Fairness where a Temporal is required" :: notes
    | .mk (.call (.mk (.path ⟨[op], _⟩) _) _) _ =>
      if F0.V11.otherOperators.contains op.text then
        notes := s!"{where_} uses {op.text}" :: notes
    | _ => pure ()
    if steps then
      if let .ok (_, atoms) := F0.V11.propertyTwo env defs state q.written then
        if atoms.any (·.still.isSome) then
          let bound := atoms.any fun a => a.still.isSome && !a.values.isEmpty
          let form := if bound then "a binder with a step predicate" else "a step predicate"
          notes := s!"{where_} uses {form}" :: notes
  return String.intercalate ", " notes.reverse

/-- A statewise proof may start the body of an outer always at every state instead of
    tracking that operator from the initial states. Both products have the same arc budget.
    A behavior proof can instead check a conjunction of such suffixes. -/
def statewiseProof (c : TemporalContext) (states : List V) (j : F0.V11.JudgedT)
    (p : F0.V11.Proof) : Option Json := do
  if p.arcs.length ≤ arcs then return p.toJson
  let .always f := j.form.plain | none
  let space ← F0.V11.Search.Linear.spaceOf c states
  let smaller ← F0.V11.Search.Linear.judge c space p.ways j f states
  guard (smaller.arcs.length ≤ arcs)
  return smaller.toJson.setObjVal! "suffix" (toJson true)

/-- The failure of a start or a step of a fair request, from a search with every judged one. -/
def failingFair (s : Subject) (c : F0.V11.FairContext) : Option RefineCertificate :=
  match F0.V11.Search.exploreR c.whole replayable with
  | .refinement tr f => if c.selected.contains f.at_ then some ⟨s.model,f,tr⟩ else none
  | _ => none

/-- A lower bound on the arcs of the one-piece product, before enumerating its truth vectors.
    For a conjunction of recurrence and response properties, guess false for every inner
    "always not q". Every outer body is then true at every state. Any constant choice for
    the outer bits except all true gives a viable false start and carries along every step.
    Each such choice therefore needs at least the stutter arc at every reachable state. -/
private def requiredArcs (f : F0.V11.Form Nat) (reached : Thunk Nat) : Nat :=
  let parts := f.conjuncts
  if parts.all (fun f => (F0.V11.Search.Linear.responseGoal f).isSome) then
    (2 ^ (parts.map (·.plain)).eraseDups.length - 1) * reached.get
  else 0

/-- The same bounded search for either reading of fairness. Only the statewise
    checker may use these proofs, since the arcs describe the quotient. -/
private def layered (c : TemporalContext) (states : List V) (holding : List F0.V11.JudgedT)
    (byEnabled : Bool := false) :
    List (Occurrence × Json) :=
  -- Build the concrete space and its layers once, on the first
  -- property that passes the conjunction bound. Keep failures too.
  let setup := Thunk.mk fun _ => F0.V11.Search.Linear.layeredProofs c states searchable byEnabled
  holding.filterMap fun j => do
    -- Even a one-state quotient cannot fit an oversized conjunction.
    -- Skip it before constructing truth vectors, without dropping siblings.
    guard (requiredArcs j.form (Thunk.mk fun _ => 1) ≤ arcs)
    let proof ← setup.get
    let p ← proof j
    guard (p.arcs.length ≤ arcs)
    pure (j.at_, p.toJson)

/-- Search only a bounded quotient, and only for requests Spock says hold.
    The kernel still checks every concrete step, including the simulation for
    every judged map, and reconstructs every clause's marked graph. -/
private def quotientRequests (f : F0.V11.FairContext) (states : List V)
    (rs : List F0.V11.FairRefined) : List (Occurrence × Json) :=
  F0.V11.Search.quotientFair f states searchable rs

private def certifyDecisions (s : Subject) (c : TemporalContext) (states : List V) (ms : Nat)
    (proofs requests : List (Occurrence × Json)) : IO Bool := do
  let mut s := s
  if !proofs.isEmpty then
    write "temporal.json" (forPlaces s "properties" (proofs.map fun (k, p) => (k,[("proof",p)])))
    s := { s with judged := some ⟨c.standings,.holds (proofs.map (·.1))⟩ }
  if !requests.isEmpty then
    write "fair.json" (forPlaces s "requests" (requests.map fun (k, p) => (k,[("proof",p)])))
    s := { s with fair := some ⟨← Report.fairs,c.standings,.holds (proofs.map (·.1)) (requests.map (·.1))⟩ }
  -- A search tree must be in order. Slots work in any order.
  let states := if Report.route .replay (s.scope none) true false states.length s.fair.isSome == .whole
    then (states.toArray.qsort fun v w => v.cmp w == .lt).toList else states
  certify s ⟨s.model,none,states⟩ ms
  return true

/-- The ordinary temporal claim can check one always body from every
state. A cycle may have no decreasing layers, but admit a bounded
quotient after stopping the walk at the response goal. -/
private def groupedCycles (c : TemporalContext) (states : List V) (holding : List F0.V11.JudgedT) :
    List (Occurrence × Json) := Id.run do
  let eligible := holding.filter fun j => (F0.V11.Search.Linear.responseGoal j.form).isSome
  if eligible.isEmpty then return []
  let some space := F0.V11.Search.Linear.spaceOf c states | return []
  let some ways := F0.V11.Search.Linear.waysOf c space true | return []
  return eligible.filterMap fun j => do
    let p ← F0.V11.Search.Linear.responseProof c space ways j j.form searchable
    guard (p.arcs.length ≤ arcs)
    pure (j.at_, p.toJson.setObjVal! "suffix" (toJson true))

/-- A claim that decides a property or a request whose spec states a fairness, if there is one to be had: a fair
    behavior on which the first of them fails, or a proof for each that holds. Only one that the engine has the same
    word for is attempted, except that a behavior found here against its word goes out too, and then the binary
    withholds it. False leaves the job to the older claims, which leave all of them open. -/
def decided (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (found : Json) : IO Bool := do
  let .ok c := F0.V11.readT g model | return false
  let .ok asked := F0.V11.placed g model .finite | return false
  let answers := ((said found).map (·.answers)).getD []
  let given := (said found).bind (·.lasso)
  unless answers.isEmpty || answers.length == c.standings.length do return false
  let places := (c.standings.map (·.1)).zip answers
  let word := fun (k : Occurrence) => ((places.find? fun x => decide (x.1 = k)).map (·.2)).getD ""
  let s : Subject := { graph := g, model, plan, filters, context := c.refined.steps.context, steps := some c.refined.steps, maps := some (c.refined,asked.map (·.1)) }
  let refuted := fun (k : Occurrence) (l : Loop V) => { s with judged := some ⟨c.standings,.refuted k l⟩ : Subject }
  let states := match F0.V11.Hint.engineStates g model found with
    | .ok vs => if vs.length > replayable then [] else vs
    | .error _ => []
  for j in c.judged do
    unless word j.at_ == "fails" do continue
    let given := given.filter fun (i, _) => (c.standings[i]?).any fun x => decide (x.1 = j.at_)
    let lasso := match given with
      | some (_, l) => (F0.V11.engineLasso g model l).toOption.filter (c.refutes j)
      -- The engine shows a prefix for a part about one state. The behavior is found here then.
      | none => match F0.V11.Search.judge c states (.ok .leaf) j with
        | .refuted l => if states.isEmpty then none else some l
        | _ => none
    if let some l := lasso then
      if ← certifyLasso (refuted j.at_ l) j.at_ l then return true
  if states.isEmpty then return ← skipped (noSearch states.length) c.standings
  -- The engine has a word on each request whose spec states a fairness, in the order of the source.
  let heard := saidFairly found
  let owing := asked.filter (·.1.standing matches .fair)
  let fair := if heard.isEmpty || heard.length != owing.length then none else (F0.V11.readF g model).toOption
  let fairWord := fun (k : Occurrence) =>
    (((owing.map (·.1.request.at_)).zip heard).find? fun x => decide (x.1 = k)).map (·.2)
  let claim := fun (out : FairRefineStatementV11.Outcome) => do
    return { s with fair := some ⟨← Report.fairs, c.standings, out⟩ : Subject }
  let holding := c.judged.filter (word ·.at_ == "holds")
  let keeping := fair.map fun f => (f, f.judged.filter (fairWord ·.refined.at_ == some "holds"))
  if states.length > searchable then
    if holding.isEmpty && !keeping.any (!·.2.isEmpty) then
      return ← skipped s!"{noSearch states.length}, no matching property to prove by layers" c.standings
    let proofs := if holding.isEmpty then [] else layered c states holding
    let requests := match keeping with
      | some (f, rs) => quotientRequests f states rs
      | none => []
    let proofs := if proofs.isEmpty && keeping.isNone then groupedCycles c states holding else proofs
    if proofs.isEmpty && requests.isEmpty then
      let why := if keeping.any (!·.2.isEmpty) then "no layered proof or fair quotient selected"
        else "no layered proof selected"
      return ← skipped s!"{noSearch states.length}, {why}" c.standings
    let some ms ← sample s states.toArray
      | return ← skipped "state sample failed before layered replay" c.standings
    return ← certifyDecisions s c states ms proofs requests
  if let some f := fair then
    if f.judged.any (fairWord ·.refined.at_ == some "fails") then
      if let some cert := failingFair s f then
        certifyMap (← claim (.violation cert.states cert.failure)) cert
        return true
      for r in f.judged do
        unless fairWord r.refined.at_ == some "fails" do continue
        if let .refuted i l := F0.V11.Search.judgeF f states (.ok .leaf) r then
          if ← certifyClause (← claim (.refuted r.refined.at_ i l)) r.refined.at_ i l then return true
  if holding.isEmpty && !keeping.any (!·.2.isEmpty) then
    let ks := (c.standings.filter (·.2 matches .unsupported _)).map (·.1)
    return ← skipped (unread plan model "no matching temporal verdict" ks) c.standings
  let some ms ← sample s states.toArray | return false
  let mut proofs : List (Occurrence × Json) := []
  let verdict := F0.V11.Search.Linear.verdicts c states
  for j in holding do
    match verdict j with
    | .holds p => if let some proof := statewiseProof c states j p then proofs := proofs ++ [(j.at_,proof)]
    | .refuted l => return ← certifyLasso (refuted j.at_ l) j.at_ l
    | _ => pure ()
  let mut requests : List (Occurrence × Json) := []
  if let some (f, rs) := keeping then
    -- Every judged request has to be safe for any of them to hold.
    if !rs.isEmpty && (failingFair s f).isNone then
      let ways := F0.V11.Search.waysOf f.temporal states
      for r in rs do
        match F0.V11.Search.judgeF f states ways r with
        | .holds p => requests := requests ++ [(r.refined.at_,p.toJson)]
        | .refuted i l => return ← certifyClause (← claim (.refuted r.refined.at_ i l)) r.refined.at_ i l
        | _ => pure ()
  if proofs.isEmpty && requests.isEmpty then
    return ← skipped "no temporal or fair refinement certificate selected" c.standings
  certifyDecisions s c states ms proofs requests

/-- The proofs of the older properties that hold, for a claim that decides a newer one. -/
def holdingOlder (c : TemporalContext) (states : List V) (word : Occurrence → String) : List (Occurrence × Json) :=
  let verdict := F0.V11.Search.Linear.verdicts c states
  c.judged.filterMap fun j =>
    if word j.at_ != "holds" then none else
    match verdict j with
    | .holds p => (statewiseProof c states j p).map (j.at_, ·)
    | _ => none

/-- The states of a closure in the order that its proof takes. A search tree must be in order. Slots work in any. -/
def ordered (s : Subject) (states : List V) : List V :=
  if Report.route .replay (s.scope none) true false states.length == .whole
    then (states.toArray.qsort fun v w => v.cmp w == .lt).toList else states

/-- The most histories that a proof about the past is searched for. Each is compared with those before it. -/
def histories : Nat := 4096

/-- A claim that decides a property of the past or a deadline, if there is one to be had: a behavior on which the first
    of them fails, or a proof for each that holds, with the older properties that hold as well. As in `decided` only one
    that the engine has the same word for is attempted. The reader takes no fairness of the model, so none has to go on.
    False leaves the job to the older claims, which leave these open. -/
def remembered (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (found : Json) : IO Bool := do
  let .ok c := F0.V11.readP g model | return false
  if c.judged.isEmpty then return false
  let .ok asked := F0.V11.placed g model .finite | return false
  let answers := ((said found).map (·.answers)).getD []
  unless answers.length == c.older.standings.length do return false
  let places := (c.older.standings.map (·.1)).zip answers
  let word := fun (k : Occurrence) => ((places.find? fun x => decide (x.1 = k)).map (·.2)).getD ""
  let steps := c.older.refined.steps
  let s : Subject := { graph := g, model, plan, filters, context := steps.context, steps := some steps,
                       maps := some (c.older.refined,asked.map (·.1)) }
  let claim := fun (out : PastStatementV11.Outcome) =>
    { s with recalling := some ⟨c.older.standings,c.judged.map (·.brief),out⟩ : Subject }
  let states := match F0.V11.Hint.engineStates g model found with
    | .ok vs => if vs.length > replayable then [] else vs
    | .error _ => []
  if states.isEmpty || states.length > searchable then return false
  for j in c.judged do
    unless word j.at_ == "fails" do continue
    if let .broken l x := F0.V11.Search.judgeP c states histories j then
      if ← certifyMiss (claim (.refuted j.at_ l)) j.at_ l x then return true
  -- An older one that fails has a claim of its own.
  if c.older.judged.any (word ·.at_ == "fails") then return false
  let mut kept : List (Occurrence × Json) := []
  for j in c.judged do
    unless word j.at_ == "holds" do continue
    match F0.V11.Search.judgeP c states histories j with
    | .kept x => kept := kept ++ [(j.at_,x.toJson)]
    | .broken l x => return ← certifyMiss (claim (.refuted j.at_ l)) j.at_ l x
    | _ => pure ()
  if kept.isEmpty then return false
  let some ms ← sample s states.toArray | return false
  let proofs := holdingOlder c.older states word
  if !proofs.isEmpty then
    write "temporal.json" (forPlaces s "properties" (proofs.map fun (k, p) => (k,[("proof",p)])))
  write "past.json" (forPlaces s "properties" (kept.map fun (k, x) => (k,[("kept",x)])))
  let s := claim (.holds (proofs.map (·.1)) (kept.map (·.1)))
  certify s ⟨model,none,ordered s states⟩ ms
  return true

/-- A claim that decides a property of branching time, if there is one to be had: the first of them that fails, or a proof
    for each that holds, with the older properties that hold as well. The rest is as in `remembered`. Here a failure needs
    the states too: for most of these properties no single behavior shows one. -/
def forked (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (found : Json) : IO Bool := do
  let .ok c := F0.V11.readW g model | return false
  if c.judged.isEmpty then return false
  let .ok asked := F0.V11.placed g model .finite | return false
  let old := c.older.older
  let answers := ((said found).map (·.answers)).getD []
  unless answers.length == old.standings.length do return false
  let places := (old.standings.map (·.1)).zip answers
  let word := fun (k : Occurrence) => ((places.find? fun x => decide (x.1 = k)).map (·.2)).getD ""
  -- An older one that fails has a claim of its own.
  if (old.judged.map (·.at_) ++ c.older.judged.map (·.at_)).any (word · == "fails") then return false
  let steps := old.refined.steps
  let s : Subject := { graph := g, model, plan, filters, context := steps.context, steps := some steps,
                       maps := some (old.refined,asked.map (·.1)) }
  let claim := fun (out : BranchStatementV11.Outcome) =>
    { s with forking := some ⟨old.standings,c.older.judged.map (·.brief),c.judged.map (·.at_),out⟩ : Subject }
  let states := match F0.V11.Hint.engineStates g model found with
    | .ok vs => if vs.length > replayable then [] else vs
    | .error _ => []
  if states.isEmpty || states.length > searchable then return false
  let some ms ← sample s states.toArray | return false
  let mut marked : List (Occurrence × Json) := []
  -- One that fails goes first. One that fails against the engine's word goes out too, and then the binary withholds it.
  for j in c.judged.filter (word ·.at_ == "fails") ++ c.judged.filter (word ·.at_ == "holds") do
    match F0.V11.Search.judgeW c states j with
    | .holds m => if word j.at_ == "holds" then marked := marked ++ [(j.at_,m.toJson)]
    | .fails m e =>
      let .ok named := F0.V11.failingReport g model e | continue
      write "branch.json" (forPlaces s "properties" [(j.at_,[("marks",m.toJson), ("failing",e.toJson)])])
      let s := { claim (.refuted j.at_ e) with lasso := some named }
      certify s ⟨model,none,ordered s states⟩ ms
      return true
    | _ => pure ()
  if marked.isEmpty then return false
  let mut kept : List (Occurrence × Json) := []
  for j in c.older.judged do
    unless word j.at_ == "holds" do continue
    if let .kept x := F0.V11.Search.judgeP c.older states histories j then kept := kept ++ [(j.at_,x.toJson)]
  let proofs := holdingOlder old states word
  if !proofs.isEmpty then
    write "temporal.json" (forPlaces s "properties" (proofs.map fun (k, p) => (k,[("proof",p)])))
  if !kept.isEmpty then write "past.json" (forPlaces s "properties" (kept.map fun (k, x) => (k,[("kept",x)])))
  write "branch.json" (forPlaces s "properties" (marked.map fun (k, m) => (k,[("marks",m)])))
  let s := claim (.holds (proofs.map (·.1)) (kept.map (·.1)) (marked.map (·.1)))
  certify s ⟨model,none,ordered s states⟩ ms
  return true

/-- A claim that decides a property about chances, if there is one to be had: the first of them that fails, or a proof for each
    that holds. The rest is as in `forked`. No other property of such a model is judged. -/
def chanced (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (found : Json) : IO Bool := do
  let .ok c := F0.V11.readD g model | return false
  if c.judged.isEmpty then return false
  let .ok asked := F0.V11.placed g model .finite | return false
  let old := c.older.older.older
  let answers := ((said found).map (·.answers)).getD []
  unless answers.length == old.standings.length do return false
  let places := (old.standings.map (·.1)).zip answers
  let word := fun (k : Occurrence) => ((places.find? fun x => decide (x.1 = k)).map (·.2)).getD ""
  let steps := old.refined.steps
  let s : Subject := { graph := g, model, plan, filters, context := steps.context, steps := some steps,
                       maps := some (old.refined,asked.map (·.1)) }
  let claim := fun (out : ProbStatementV11.Outcome) =>
    { s with chancing := some ⟨old.standings,c.judged.map fun j => (j.at_,j.ask),out⟩ : Subject }
  let states := match F0.V11.Hint.engineStates g model found with
    | .ok vs => if vs.length > replayable then [] else vs
    | .error _ => []
  if states.isEmpty || states.length > searchable then return false
  let some ms ← sample s states.toArray | return false
  let mut kept : List (Occurrence × Json) := []
  -- One that fails goes first, also against the engine's word. Then the binary withholds it.
  for j in c.judged.filter (word ·.at_ == "fails") ++ c.judged.filter (word ·.at_ == "holds") do
    match F0.V11.Search.judgeD c states j with
    | .holds x => if word j.at_ == "holds" then kept := kept ++ [(j.at_,x.toJson)]
    | .fails x v =>
      let .ok named := F0.V11.failingReport g model (.start v) | continue
      write "odds.json" (forPlaces s "properties" [(j.at_,[("odds",x.toJson), ("start",v.toJson)])])
      let s := { claim (.refuted j.at_ v) with lasso := some named }
      certify s ⟨model,none,ordered s states⟩ ms
      return true
    | _ => pure ()
  if kept.isEmpty then return false
  write "odds.json" (forPlaces s "properties" (kept.map fun (k, x) => (k,[("odds",x)])))
  certify (claim (.holds (kept.map (·.1)))) ⟨model,none,ordered s states⟩ ms
  return true

/-- A claim that decides a property of a model with constraints, if there is one to be had: a trace or a fair behavior on which
    the first of them fails, or a proof for each that holds. As in `decided` only one that the engine has the same word for
    is attempted. False leaves the job to the older claims, which leave all of them open. -/
def confinedly (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (found : Json) : IO Bool := do
  let .ok c := F0.V11.readQ g model | return false
  if c.judged.isEmpty then
    let ks := (c.standings.filter (·.2 matches .unsupported _)).map (·.1)
    return ← skipped (unread plan model "no property selected by the constrained reader" ks) c.standings
  let .ok asked := F0.V11.placed g model .finite | return false
  let answers := ((said found).map (·.answers)).getD []
  let given := (said found).bind (·.lasso)
  unless answers.length == c.standings.length do return false
  let places := (c.standings.map (·.1)).zip answers
  let word := fun (k : Occurrence) => ((places.find? fun x => decide (x.1 = k)).map (·.2)).getD ""
  let steps := c.refined.steps
  let s : Subject := { graph := g, model, plan, filters, context := steps.context, steps := some steps,
                       maps := some (c.refined,asked.map (·.1)) }
  let older ← Report.answers
  let claim := fun (out : ConfinedStatementV11.Outcome) => { s with confining := some ⟨older,c.standings,out⟩ : Subject }
  let failing := c.judged.filter (word ·.at_ == "fails")
  -- The behavior of the engine needs no list of states.
  for j in failing do
    let shown := do
      let (i, l) ← given
      let (k, _) ← c.standings[i]?
      guard (decide (k = j.at_))
      (F0.V11.engineLasso g model l).toOption.filter (c.refutes j)
    if let some l := shown then
      if ← certifyWithin (claim (.refuted j.at_ l)) then return true
  let states := match F0.V11.Hint.engineStates g model found with
    | .ok vs => if vs.length > replayable then [] else vs
    | .error _ => []
  -- The way to a state or a step is found here, from all of the states, and so is a proof from few of them.
  if states.isEmpty then return ← skipped (noSearch states.length) c.standings
  if failing.isEmpty && states.length > searchable then
    let descending := Thunk.mk fun _ => (F0.V11.Search.descendingWaysQ c states).map F0.V11.treeOf
    let routes := Thunk.mk fun _ => F0.V11.Search.routesQ searchable arcs c states
    let mut kept := []
    let mut gaps : List String := []
    for j in c.judged do
      unless word j.at_ == "holds" do continue
      let key := F0.V11.occurrenceKey j.at_
      if !j.duties.isEmpty && j.duties.all (fun d => d matches .live (.eventually (.always (.atom _)))) then
        if let some ways := descending.get then
          if F0.V11.Search.stabilityQ c states j ways then
            kept := (j.at_, (F0.V11.KeptQ.mk ways []).toJson) :: kept
            continue
        gaps := s!"{key}: no descending fair continuation for stability" :: gaps
        continue
      let ds ← match F0.V11.Search.responsesQ c states j searchable arcs with
        | .ok ds => pure ds
        | .error e => do
          let some ds := F0.V11.Search.groupedResponsesQ c states j searchable arcs
            | gaps := s!"{key}: {e}" :: gaps; continue
          pure ds
      let some ways := routes.get
        | gaps := "no fair continuation found from every admitted state" :: gaps; continue
      kept := (j.at_, (F0.V11.KeptQ.mk ways ds).toJson) :: kept
    if kept.isEmpty then
      return ← skipped (String.intercalate ", " (noSearch states.length :: gaps.reverse)) c.standings
    let some ms ← sample s states.toArray | return false
    kept := kept.reverse
    write "confined.json" (forPlaces s "properties" (kept.map fun (k, x) => (k,[("kept",x)])))
    certify (claim (.holds (kept.map (·.1)))) ⟨model,none,ordered s states⟩ ms
    return true
  let trails := F0.V11.Search.trails c.context
  for j in failing do
    if let some tr := F0.V11.Search.exitOf c trails j then
      if ← certifyWithin (claim (.broken j.at_ tr)) then return true
  if states.length > searchable then
    return ← skipped (noSearch states.length) c.standings
  let some ms ← sample s states.toArray | return false
  let ways := F0.V11.Search.waysQ c states
  let mut kept : List (Occurrence × Json) := []
  let mut gaps : List String := []
  for j in c.judged do
    unless ["holds","fails"].contains (word j.at_) do continue
    let at_ := F0.V11.occurrenceKey j.at_
    match F0.V11.Search.judgeQ c trails states ways j with
    | .holds p =>
      let size := (p.dead.map (·.arcs.length)).sum
      -- A small table can still have many edges per state. Keep the
      -- concrete continuation and replace only an oversized reply product.
      let fits :=
        if size ≤ arcs then some p.dead
        else if word j.at_ == "holds" then F0.V11.Search.groupedResponsesQ c states j searchable arcs
        else none
      if let some ds := fits then kept := kept ++ [(j.at_, (F0.V11.KeptQ.mk p.ways ds).toJson)]
      else gaps := s!"{at_}: constrained temporal certificate has {size} arcs, limit {arcs}" :: gaps
    | .broken tr => return ← certifyWithin (claim (.broken j.at_ tr))
    | .refuted l => return ← certifyWithin (claim (.refuted j.at_ l))
    | .unclosed => gaps := s!"{at_}: no fair continuation found from every admitted state" :: gaps
    | .undefined => gaps := s!"{at_}: no defined constrained proof or replayable violation" :: gaps
  if kept.isEmpty then
    unless gaps.isEmpty do return ← skipped (String.intercalate ", " gaps.reverse) c.standings
    return ← skipped "no constrained temporal certificate selected" c.standings
  write "confined.json" (forPlaces s "properties" (kept.map fun (k, x) => (k,[("kept",x)])))
  let s := claim (.holds (kept.map (·.1)))
  certify s ⟨model,none,ordered s states⟩ ms
  return true

/-- A model with what the claim is about beside its states. -/
def subject (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) (filters : List F0.V11.Filter)
    (steps : StepContext) : IO Subject := do
  let normal ← Report.composed
  let s : Subject := { graph := g, model, plan, filters, context := steps.context, steps := some steps,
                       handlers := ← Report.handlers, generics := ← Report.generics }
  if plan.pending.isEmpty && normal.isNone then return { s with steps := if steps.setting.isSome then some steps else none }
  match F0.V11.placed g model .finite with
  | .ok xs =>
    let maps : RefineContext := ⟨steps,xs.map fun x => (x.1.request.at_,x.1.standing),xs.filterMap (·.2)⟩
    if let some n := normal then
      unless n.places maps do refuse "unsupported source: a setting without a place"
      unless n.commits model steps.context do refuse "unsupported source: a step that can take an operation back"
    return { s with maps := some (maps,xs.map (·.1)) }
  | .error why => refuse s!"unsupported source: {F0.V11.Search.describe why}"

/-- Check each recurring duty from every state. The bound is for the sum
over the original property, including all the instances of a binder. -/
private def suffixProof (c : TemporalContext) (space : F0.V11.Search.Linear.Space) (ways : F0.V11.Map F0.V11.Way)
    (encoded : Thunk Json) (j : F0.V11.JudgedT) (grouped : Bool) : Option Json := do
  -- Several enabled actions may give the same marked step, including a
  -- stutter. Replay still checks every concrete successor with Product.tight.
  let space := { space with next := space.next.map fun row => row.toList.eraseDups.toArray }
  let mut left := arcs
  let mut parts := #[]
  for part in j.form.conjuncts do
    let .always body := part.plain | none
    let p ← if grouped then
      F0.V11.Search.Linear.responseProof c space ways j part searchable
    else
      F0.V11.Search.Linear.judge c space ways j body space.states.toList
    guard (p.arcs.length ≤ left)
    left := left - p.arcs.length
    parts := parts.push (Json.mkObj [("nodes", p.nodes.toJson toJson), ("empty", p.empty.toJson)])
  return Json.mkObj [("ways", encoded.get), ("suffixes", .arr parts)]

/-- Prove every conjunct from the initial states. The arc budget belongs
    to the source occurrence, not to each of its parts. -/
private def separateProducts (verdict : F0.V11.JudgedT → F0.V11.Search.FoundT)
    (j : F0.V11.JudgedT) : Except String Json := do
  let mut proofs := #[]
  let mut used := 0
  for f in j.form.conjuncts do
    let .holds p := verdict { j with form := f }
      | throw s!"no product proof for conjunct {proofs.size}"
    used := used + p.arcs.length
    if used > arcs then throw s!"separate products need at least {used} arcs"
    proofs := proofs.push p.toJson
  return .arr proofs

/-- A watched view must answer even off the counterexample. Check the proposed state set
before writing it for kernel replay. A plain lasso still needs no closure. -/
private def withViews (model : String) (c : F0.V11.BehaviorContext) (states : Thunk (List V))
    (goal : Option F0.V11.Goal) (emit : Option Certificate → IO Bool) : IO Bool := do
  if c.model.views.isEmpty && goal.all (·.views.isEmpty) then return ← emit none
  let states := states.get
  if states.isEmpty then return false
  let sorted := (states.toArray.qsort fun v w => v.cmp w == .lt).toList
  let tree := F0.V11.build sorted
  unless c.program.starts.all tree.has && F0.V11.clean c.program tree tree && c.sees tree do return false
  if let some f := goal then
    unless c.goalSees f.refined.at_ tree do return false
  emit (some ⟨model, none, sorted⟩)

/-- Properties and fair requests under a single reading of the model's fairness. -/
def decidedBroadly (s : Subject) (lists : BehaviorStatementV11.Lists) (found : Json)
    (supplied : Option (Nat × Json)) : IO Bool := do
  let .ok c := F0.V11.readB s.graph s.model | return false
  -- A claim that decides a property is about the steps and the requests as well, also if there are none.
  let s := { s with steps := some (s.steps.getD c.refined.steps), maps := some (s.maps.getD (c.refined,[])) }
  let answers := ((said found).map (·.answers)).getD []
  unless answers.isEmpty || answers.length == lists.asked.length do return false
  let heard := saidFairly found
  let owing := ((s.maps.map (·.2)).getD []).filter (·.standing matches .fair)
  unless heard.isEmpty || heard.length == owing.length do return false
  let words := ((lists.asked.map (·.1)).zip answers) ++ ((owing.map (·.request.at_)).zip heard)
  let word := fun (k : Occurrence) => ((words.find? fun x => decide (x.1 = k)).map (·.2)).getD ""
  let claim := fun (out : BehaviorStatementV11.Outcome) => { s with behaving := some ⟨lists,out⟩ : Subject }
  -- Recheck the source occurrence, every edge including the closing one, and the expanded fairness.
  let witness : Option (Occurrence × Loop V) := do
    let (i, raw) ← supplied
    guard (answers[i]? == some "fails")
    let (k, _) ← lists.asked[i]?
    let l ← (F0.V11.engineLasso s.graph s.model raw).toOption
    guard (F0.V11.brokenT c.temporal k l)
    pure (k, l)
  -- Plain supplied loops do not need the state set, even when the engine has one.
  let closure := Thunk.mk fun _ => match F0.V11.Hint.engineStates s.graph s.model found with
    | .ok vs => if vs.length > replayable then [] else vs
    | .error _ => []
  let property := fun k l => withViews s.model c closure none (certifyLasso (claim (.refuted k l)) k l ·)
  if let some (k, l) := witness then
    if ← property k l then return true
  let states := closure.get
  -- Mixed histories and pending refinements keep their existing routes.
  let recurring := lists.owed.isEmpty && lists.asked.all (·.2.judged)
  let responses := recurring && c.judged.any fun j =>
    word j.at_ == "holds" && j.form.conjuncts.any (fun | .leadsTo p q => p.still && q.still | _ => false)
  let large := states.length > searchable
  if states.isEmpty then
    let ks := (c.asks.filter (·.2 matches .unsupported _)).map (·.1)
    return ← skipped (unread s.plan s.model (noSearch states.length) ks) c.asks
  if large && !responses then
    let rs := c.fair.judged.filter (word ·.refined.at_ == "holds")
    let requests := quotientRequests c.fair states rs
    let holding := c.judged.filter (word ·.at_ == "holds")
    let proofs := if holding.isEmpty then [] else layered c.temporal states holding (byEnabled := true)
    if !proofs.isEmpty || !requests.isEmpty then
      let some ms ← sample s states.toArray | return false
      if !proofs.isEmpty then
        write "temporal.json" (forPlaces s "properties" (proofs.map fun (k, p) => (k,[("proof",p)])))
      if !requests.isEmpty then
        write "fair.json" (forPlaces s "requests" (requests.map fun (k, p) => (k,[("proof",p)])))
      let s := claim (.holds (proofs.map (·.1)) (requests.map (·.1)))
      certify s ⟨s.model,none,(states.toArray.qsort fun v w => v.cmp w == .lt).toList⟩ ms (!proofs.isEmpty) proofs
      return true
    -- A cycle need not have a fair stutter. If layers gave no proof,
    -- try the same bounded suffix search as for an explicit leads_to.
    unless recurring && holding.any (fun j =>
        j.form.conjuncts.all fun f => (F0.V11.Search.Linear.responseGoal f).isSome) do
      let ks := (c.asks.filter (·.2 matches .unsupported _)).map (·.1)
      let why := if holding.isEmpty && rs.isEmpty then noSearch states.length
        else if !holding.isEmpty && !rs.isEmpty then s!"{noSearch states.length}, no layered proof or fair quotient selected"
        else if !holding.isEmpty then s!"{noSearch states.length}, no layered proof selected"
        else s!"{noSearch states.length}, no fair quotient selected"
      return ← skipped (unread s.plan s.model why ks) c.asks
  if c.goals.any (word ·.refined.at_ == "fails") then
    if let some cert := failingFair s c.fair then
      certifyMap (claim (.violation cert.states cert.failure)) cert
      return true
  let some ms ← sample s states.toArray | return false
  let ways := Thunk.mk fun _ => F0.V11.Search.waysOf c.temporal states
  let found := do
    let space ← F0.V11.Search.Linear.spaceOf c.temporal states
    pure (space, ← F0.V11.Search.Linear.waysOf c.temporal space large)
  -- The same path table appears in every successful suffix proof.
  -- Encode it once, only if a complete set of suffixes fits.
  let suffixes := found.map fun (space, paths) =>
    (space, paths, Thunk.mk fun _ => paths.toJson F0.V11.Way.toJson)
  let verdict := F0.V11.Search.Linear.inSpace c.temporal found fun j =>
    F0.V11.Search.judge c.temporal states ways.get j
  let reached := Thunk.mk fun _ => match F0.V11.Search.exploreR c.refined searchable with
    | .closed vs => vs.length
    | _ => 0
  let mut gaps := []
  let mut proofs : List (Occurrence × Json) := []
  for j in c.judged do
    unless ["holds","fails"].contains (word j.at_) do continue
    let key := s!"properties@{j.at_.position}[{j.at_.index}]"
    -- Only the quotient can enter the bounded product search on a large
    -- closure. Its cycles cannot establish a counterexample.
    if large then
      if word j.at_ == "holds" then
        if let some (space, paths, encoded) := suffixes then
          if let some proof := suffixProof c.temporal space paths encoded j true then
            proofs := proofs ++ [(j.at_, proof)]
      continue
    if word j.at_ == "holds" then
      let least := requiredArcs j.form reached
      if recurring && least > 0 && j.form.conjuncts.length > 1 then
        if let some (space, paths, encoded) := suffixes then
          -- A recurrence has its own goal to group by, even without a
          -- leads_to sibling. Replay still checks every concrete step.
          let proof := suffixProof c.temporal space paths encoded j false <|>
            suffixProof c.temporal space paths encoded j true
          if let some proof := proof then
            proofs := proofs ++ [(j.at_, proof)]
            continue
      if least > arcs then
        match separateProducts verdict j with
        | .ok ps => proofs := proofs ++ [(j.at_,ps)]
        | .error why =>
          gaps := s!"{key}: product needs at least {least} arcs, {why}, limit {arcs}" :: gaps
        continue
      -- Independent visits need not recur. Try smaller initial-state products
      -- before enumerating a truth vector per state for the entire conjunction.
      -- The estimate counts candidates, not required arcs, so retain the whole
      -- product as a fallback when the parts do not fit together.
      let parts := j.form.conjuncts
      if parts.length > 1 && parts.all (fun | .eventually q => q.still | _ => false) &&
          states.length * 2 ^ parts.length > arcs then
        if let .ok ps := separateProducts verdict j then
          proofs := proofs ++ [(j.at_, ps)]
          continue
    match verdict j with
    | .holds p =>
      if p.arcs.length ≤ arcs then proofs := proofs ++ [(j.at_,p.toJson)]
      else gaps := s!"{key}: product needs {p.arcs.length} arcs, limit {arcs}" :: gaps
    | .refuted l =>
      if ← property j.at_ l then return true
    | _ => pure ()
  let mut requests : List (Occurrence × Json) := []
  -- Every judged request has to be safe for any of them to hold.
  if !c.goals.isEmpty && (failingFair s c.fair).isNone then
    for r in c.goals do
      unless ["holds","fails"].contains (word r.refined.at_) do continue
      match F0.V11.Search.judgeF c.fair states ways.get r.fair with
      | .holds p => requests := requests ++ [(r.refined.at_,p.toJson)]
      | .refuted i l =>
        if ← withViews s.model c closure (some r)
            (certifyClause (claim (.broken r.refined.at_ i l)) r.refined.at_ i l ·) then return true
      | _ => pure ()
  let left := c.asks.filter fun (k, _) => !proofs.any (·.1 == k)
  let ks := (left.filter (·.2 matches .unsupported _)).map (·.1)
  let why := if gaps.isEmpty then "no product selected for open properties" else String.intercalate ", " gaps.reverse
  if proofs.isEmpty && requests.isEmpty then
    if large then
      return ← skipped s!"{noSearch states.length}, no bounded response quotient proof" c.asks
    let why := if gaps.isEmpty then "no temporal or fair refinement certificate selected" else why
    return ← skipped (unread s.plan s.model why ks) c.asks
  unless gaps.isEmpty && ks.isEmpty do selectionNote (unread s.plan s.model why ks) left
  if !proofs.isEmpty then
    write "temporal.json" (forPlaces s "properties" (proofs.map fun (k, p) => (k,[("proof",p)])))
  if !requests.isEmpty then
    write "fair.json" (forPlaces s "requests" (requests.map fun (k, p) => (k,[("proof",p)])))
  let s := claim (.holds (proofs.map (·.1)) (requests.map (·.1)))
  -- A search tree must be in order.
  certify s ⟨s.model,none,(states.toArray.qsort fun v w => v.cmp w == .lt).toList⟩ ms
    (suffixCandidates := proofs)
  return true

/-- A claim that covers the symmetry of the model, by one representative of each orbit. The states that they stand for
    are bounded like those of any other claim. False leaves the job to the older claims, which leave the symmetry
    out. -/
def reduced (model : String) (plan : F0.Loading.Plan) (o : F0.V11.OrbitContext) (limit : Nat) : IO Bool := do
  unless (← F0.V11.OrbitSearch.main ["graph.json",model,toString limit]) == 0 do return false
  let c ← F0.V11.orbitCertificate "orbit.json"
  if c.failure.isNone && c.count > limit then
    IO.FS.removeFile "orbit.json"
    return false
  let states := if c.failure.isSome then c.trace.length else c.count
  finish { receipt := ⟨"",""⟩, model, semantics := "v1.1", strategy := "replay", scope := Report.scopeO plan,
           handlers := none, generics := none, steps := none, refinements := Report.refinements none none,
           symmetry := some ⟨o.symmetry,if c.failure.isSome then none else some c.count⟩,
           failure := c.failure.map .state, states } 0 [("route",toJson Report.Route.orbit.name)]
  return true

/-- A model without states. What the engine says of its assumptions only saves work here: those that it found true
    are not evaluated, but only cut into pieces. -/
def assume (c : F0.V11.AssumeContext) : IO Unit := do
  let omitted := AssumeStatementV11.uncovered c
  if (← IO.FS.readFile "hint.json") != "null" then refuse "hint rejected: a model without states"
  settle ⟨omitted,[],[]⟩
  let said ← IO.ofExcept (Json.parse (← IO.FS.readFile "engine.json"))
  let agreed := match said.getObjValAs? String "assumptions", said.getObjValAs? Nat "index" with
    | .ok "checked", _ => c.assumptions.length
    | .ok _, .ok index => index
    | _, _ => 0
  -- If the engine is wrong, then nothing that it said is used.
  let (found, micros) ← try F0.V11.Search.Pieces.plan c agreed
    catch _ => try F0.V11.Search.Pieces.plan c 0
      catch e => refuse s!"unsupported: {e}"
  let out ← IO.ofExcept found.out
  write "assume.json" (toJson found)
  write "packet.json" (toJson (← Report.assumePacket out))
  write "plan.json" (.mkObj [("route","assumptions"), ("semantics","v1.1"), ("answers",found.plans.length),
    ("outcome",found.outcome), ("micros",toJson micros)])

def propose : IO Unit := do
  if let some (read, _) ← Report.expanded then write "graph.json" (Surface.encGraph read)
  let model ← Report.model
  let source ← Report.source
  let form ← match Report.formOf source model with
    | .ok form => pure form
    | .error (.admission why) => refuse s!"unsupported source: {why}"
    | .error why => refuse s!"unsupported source: {F0.V11.Search.describeIn source why}"
  if let .assumptions c := form then return ← assume c
  -- The proof is about another graph than the source. Its claim covers the steps and every request, or there is none.
  let rewritten := (← Report.composed).isSome
  let g ← Report.input
  let (plan,filters) ← match F0.V11.prepare g model with
    | .ok r => pure r
    | .error why => refuse s!"unsupported source: {why}"
  let limit ← budget
  let hint ← IO.ofExcept (Json.parse (← IO.FS.readFile "hint.json"))
  let found ← IO.ofExcept (Json.parse (← IO.FS.readFile "engine.json"))
  let listing := (F0.V11.listing plan model).toOption.join
  let sets := listing.isSome
  -- A claim has to be about the steps if the model sets step properties or `refines`.
  let stepped := sets || rewritten || !plan.pending.isEmpty
  -- A claim about a property or a fair request comes from the engine's word alone. A model with constraints has a reader
  -- of its own for the properties, and none for the fair requests.
  let judging := hint.isNull && filters.isEmpty
  let some' := fun (ws : List String) => ws.any (["holds","fails"].contains ·)
  let broad ← if judging then Report.broadly else pure none
  let words := judging && !rewritten && (said found).isSome
  let fair := judging && !rewritten && some' (saidFairly found)
  let bounded := hint.isNull && !filters.isEmpty && !rewritten && (said found).isSome
  -- A symmetry comes first: no other claim covers it, and this one leaves out nothing else that they cover.
  if hint.isNull && !rewritten && (← IO.FS.readFile "plain") != "yes" then
    -- If this takes too long, `check.py` asks again without it.
    if (F0.V11.leftOut plan "symmetry") matches .ok (some _) then write "orbit.begun" (toJson true)
    if let some o := Report.orbits g model plan then
      if (← IO.FS.readFile "consent") == "yes" || (Report.scopeO plan).omitted.isEmpty then
        settle (Report.scopeO plan)
        if ← reduced model plan o limit then return
  if let some r ← Report.history found then
    return ← symbolic (Report.scopeP plan filters [] r) listing (some []) model (past := some (← Report.past r none))
  -- Loading can take long. Any claim below omits at least this much, so consent is asked for first.
  let broad := broad.filter fun _ => some' (((said found).map (·.answers)).getD [] ++ saidFairly found)
  match broad, F0.V11.placed g model .finite with
  | some lists, .ok xs =>
    settle (Report.scopeB plan filters (xs.map (·.1)) ⟨lists,.holds
      ((lists.asked.filter (·.2.judged)).map (·.1)) ((lists.owed.filter (·.2.judged)).map (·.1))⟩)
  | _, _ =>
    let scope ← least g model plan filters sets (words || bounded) fair
    -- The final settle still requires consent unless a continuation was found.
    unless scope.omitted.map Prod.fst == ["fairness"] && (← Report.standalone scope).isSome do
      settle scope
  -- A job that ends without an outcome still says what it was about. It has decided no request.
  write "scope.json" (toJson (← Report.settled (Report.scope plan filters sets)))
  if bounded then
    if ← confinedly g model plan filters found then return
  -- Past the cap there is one attempt at a proof by induction, by the same rule and with the same settings for every
  -- model. `readS` and `readC` list every start, which it must not need. Only a behavior on which a property fails
  -- goes before it, as everywhere. A supplied lasso can witness this even without a state set.
  -- A job for a proposal of the proposer is one too, whatever the size, and has no word on anything else.
  let proposed := (found.getObjVal? "induction").isOk
  let past := hint.isNull && !rewritten && Report.eligible plan filters && (proposed || (found.getObjVal? "large").isOk)
  -- Such a job replays nothing. The finite route is another job.
  if proposed && !past then refuse "no rule for a proof by induction"
  if let some lists := broad then
    -- Engine states are in the source representation, not a rewritten normal form.
    let given := if words then (said found).bind (·.lasso) else none
    if !past || given.isSome then
      if let .ok steps := F0.V11.readS g model then
        if ← decidedBroadly (← subject g model plan filters steps) lists found given then return
  if past && (broad.isSome || !words) then return ← induct g model plan filters listing
  -- A model that is past the cap and gets none is told why.
  let untried := "limit: state count, without an attempt by induction: " ++
    if rewritten then "there is no rule for handlers, generic functions or imports"
    else if !Report.eligible plan filters then "step constraints with refinement or rankings"
    else "the engine did not find the model too large"
  -- The engine says if it has a word on branching time, on the past or on a deadline. A claim about fair requests has no
  -- place for those. Branching time goes first, because its claim has the older properties too.
  if words && !fair && broad.isNone && (found.getObjVal? "branching").isOk then
    if ← forked g model plan filters found then return
  -- A model with a property about chances has no other kind.
  if words && !fair && broad.isNone && (found.getObjVal? "chances").isOk then
    if ← chanced g model plan filters found then return
  if words && !fair && broad.isNone && (found.getObjVal? "past").isOk then
    if ← remembered g model plan filters found then return
  if broad.isNone && (words || fair) then
    if ← decided g model plan filters found then return
  if judging && !rewritten && !words && !fair && broad.isNone then
    if let .ok (q :: qs) := F0.V11.queries plan then
      let why := unread plan model "no temporal answer supplied for replay" ((q :: qs).map (·.at_)) false
      selectionNote why ([] : List (Occurrence × F0.V11.AskedT))
  let describe := if rewritten then F0.V11.Search.describe else F0.V11.Search.describeIn g
  let c ← match F0.V11.readC g model with
    | .ok c => pure c
    | .error why =>
      let why := describe why
      refuse (if hint.isNull then s!"unsupported source: {why}" else s!"hint rejected: {why}")
  let states : Subject := { graph := g, model, plan, filters, context := c, steps := none }
  -- A claim that leaves the step properties out, and says so. It leaves every request open too, because a
  -- request is about the steps that the step properties are about. Without consent there is none.
  let narrower (why : String) : IO Unit := do
    if rewritten || (← IO.FS.readFile "consent") != "yes" then refuse s!"unsupported step property: {why}"
    settle (states.scope none)
    replay states limit hint found untried fun why => refuse s!"unsupported: {why}"
  if !stepped then
    replay states limit hint found untried narrower
  else match F0.V11.readS g model with
    | .ok s => replay (← subject g model plan filters s) limit hint found untried narrower
    | .error why => narrower (describe why)

end Select
