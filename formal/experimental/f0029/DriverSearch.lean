import FiniteFiles
import ModelConstraints

/- Experimental installed proposer. Plain and constrained searches share
the unique-state budget. Neither a cap nor a proposal proves anything. -/
namespace F0029.Finite.DriverSearch
open Machine Pipeline TypedTLA Lean

inductive Stage where
  | initial
  | successor

/-- Why the model did not load, in load order. -/
inductive LoadStop where
  | constant (key : String)
  | assumptionFault (index : Nat)
  | assumptionRejected (index : Nat)
  | initFault
  | noInitialState

/-- `internal` is a proposer inconsistency, never a fact about the model or a
budget. `wall` is the cooperative finite-only deadline. -/
inductive Stop where
  | refused (why : String)
  | openGoal (why : String)
  | load (failure : LoadStop) (why : String)
  | internal (why : String)
  | cap (stage : Stage) (limit admitted : Nat)
  | wall (limit observed : Nat)

def LoadStop.json : LoadStop → Json
  | .constant key => Json.mkObj [("kind",.str "constant_fault"),("key",.str key)]
  | .assumptionFault i => Json.mkObj [("kind",.str "assumption_fault"),("index",toJson i)]
  | .assumptionRejected i => Json.mkObj [("kind",.str "assumption_rejected"),("index",toJson i)]
  | .initFault => Json.mkObj [("kind",.str "init_fault")]
  | .noInitialState => Json.mkObj [("kind",.str "no_initial_state")]

def LoadStop.of : Machine.Load → Option LoadStop
  | .constantFault key => some (.constant key)
  | .fault i => some (.assumptionFault i)
  | .rejected i => some (.assumptionRejected i)
  | .ready => none

def Stop.json : Stop → Json
  | .refused why => Json.mkObj [("outcome",.str "unsupported"),("reason",.str why)]
  | .openGoal why => Json.mkObj [("outcome",.str "inconclusive"),("reason",.str why)]
  | .load failure why =>
    Json.mkObj [("outcome",.str "inconclusive"),("reason",.str why),("load",failure.json)]
  | .internal why => Json.mkObj [("outcome",.str "internal"),("reason",.str why)]
  | .wall limit observed =>
    Json.mkObj [("outcome",.str "inconclusive"),("reason",.str s!"finite wall limit of {limit} ms"),
      ("wall", Json.mkObj [("limit_ms",toJson limit),("observed_ms",toJson observed)])]
  | .cap stage limit admitted =>
    let (kind,why) := match stage with
      | .initial => ("initial",s!"initial frontier exceeds {limit} states")
      | .successor => ("successor",s!"more than {limit} states")
    Json.mkObj [("outcome",.str "inconclusive"),("reason",.str why),
      ("cap", Json.mkObj [("stage",.str kind),("limit",toJson limit),("admitted",toJson admitted)])]

abbrev Search := ExceptT Stop IO

/-- A wall limit in ms and how to read the time elapsed since the leaf started. -/
structure Deadline where
  limit : Nat
  elapsed : IO Nat

def Deadline.since (start limit : Nat) : Deadline :=
  ⟨limit, do return (← IO.monoMsNow) - start⟩

def overdue (clock : Option Deadline) : Search Unit := do
  let some d := clock | return
  let elapsed ← d.elapsed
  if elapsed ≥ d.limit then throw (.wall d.limit elapsed)

def encoded (x : Except String α) : Search α :=
  match x with
  | .ok a => pure a
  | .error why => throw (.internal s!"state encoding: {why}")

def bounded (base : Checked g name) (m : Model) (filtered : Bool) (limit : Nat)
    (clock : Option Deadline) : Search Payload := do
  if filtered then
    unless ready base do throw (.openGoal "load or initialization failed")
  else if let some failure := LoadStop.of base.load then
    throw (.load failure s!"load: {repr base.load}")
  let (starts,false) := m.evA (fun _ => none) m.init
    | throw (if filtered then .openGoal "initialization fault"
        else .load .initFault "initialization fault")
  let mut seen : Std.TreeSet Val compare := {}
  let mut queue : Array (Val × List Val) := #[]
  for v in starts do
    if filtered then
      let some admitted := m.stateIn v | throw (.openGoal "initial constraint fault")
      unless admitted do continue
    unless seen.contains v do
      if seen.size >= limit then throw (.cap .initial limit seen.size)
      seen := seen.insert v
      queue := queue.push (v,[])
  if queue.isEmpty then
    throw (if filtered then .openGoal "no admitted initial state"
      else .load .noInitialState "no initial state")
  if filtered then
    unless checkGlobalC m (Tree.ofList seen.toList) do
      throw (.openGoal "invalid initial constraint or excluded initial invariant")
  for i in [:limit] do
    -- A search that has run out of states is finished, even past the deadline.
    let some (v,tail) := queue[i]? | break
    overdue clock
    if let some f := diagnose base v then
      return .failure f (← encoded ((v :: tail).mapM encode))
    let (vs,false) := m.evA (Model.env v) m.next | throw (.internal "unclassified step fault")
    for w in vs do
      if filtered then
        unless stepOkB m v w do throw (.openGoal "constraint fault or failed invariant on excluded successor")
        unless m.inModel v w == some true do continue
      unless seen.contains w do
        if seen.size >= limit then throw (.cap .successor limit seen.size)
        seen := seen.insert w
        queue := queue.push (w,v :: tail)
  return .closure (← encoded (seen.toList.mapM encode))

def propose (g : _root_.Surface.Graph) (name : String) (limit : Nat) (filtered : Bool)
    (clock : Option Deadline) : Search Payload := do
  if filtered then
    let some c := produceConstrained g name
      | throw (.refused "expected a final nonempty list of resolved state constraints on an inline model")
    return ← bounded c.base c.model true limit clock
  unless g.models.contains name do throw (.refused s!"unknown model {name}")
  if g.files.isEmpty || g.files.length > 2 then throw (.refused "unit count")
  let some header := Frame.selectInput g name | throw (.refused "model frame or policy")
  if let .error why := resolveInput g name header then throw (.refused (reprStr why))
  let some s := readSource g name | throw (.refused "unresolved property or assumption")
  let some evidence := derive s | throw (.refused "typing of a resolved declaration or request")
  let c : Checked g name := ⟨s,evidence⟩
  bounded c c.model false limit clock

def generate (filtered : Bool) : IO Unit := do
  let start ← IO.monoMsNow
  let (raw,g,name) ← input
  let some limit := (← IO.FS.readFile "limit").trimAscii.toString.toNat?
    | throw (IO.userError "invalid state limit")
  -- Only finite-only writes a wall limit. Its absence keeps the earlier search.
  let clock ← if (← System.FilePath.pathExists "wall_ms") then
      match (← IO.FS.readFile "wall_ms").trimAscii.toString.toNat? with
      | some wall => pure (some (Deadline.since start wall))
      | none => throw (IO.userError "invalid wall limit")
    else pure none
  let result ← match ← (propose g name limit filtered clock).run with
    | .error stop => pure stop.json
    | .ok payload => do
      IO.FS.writeFile "candidate.json" (toJson (⟨raw,name,payload⟩ : Artifact)).compress
      pure (Json.mkObj [("outcome",.str "candidate")])
  IO.FS.writeFile "proposal.json" result.compress

end F0029.Finite.DriverSearch
