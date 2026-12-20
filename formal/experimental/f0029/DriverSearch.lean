import FiniteFiles
import ModelConstraints

/- Experimental installed proposer. Plain and constrained searches share
the unique-state budget. Neither a cap nor a proposal proves anything. -/
namespace F0029.Finite.DriverSearch
open Machine Pipeline TypedTLA Lean

inductive Stage where
  | initial
  | successor

inductive Stop where
  | refused (why : String)
  | openGoal (why : String)
  | cap (stage : Stage) (limit admitted : Nat)

def Stop.json : Stop → Json
  | .refused why => Json.mkObj [("outcome",.str "unsupported"),("reason",.str why)]
  | .openGoal why => Json.mkObj [("outcome",.str "inconclusive"),("reason",.str why)]
  | .cap stage limit admitted =>
    let (kind,why) := match stage with
      | .initial => ("initial",s!"initial frontier exceeds {limit} states")
      | .successor => ("successor",s!"more than {limit} states")
    Json.mkObj [("outcome",.str "inconclusive"),("reason",.str why),
      ("cap", Json.mkObj [("stage",.str kind),("limit",toJson limit),("admitted",toJson admitted)])]

def bounded (base : Checked g name) (m : Model) (filtered : Bool) (limit : Nat) :
    Except Stop Payload := do
  if filtered then
    unless ready base do throw (.openGoal "load or initialization failed")
  else if base.load != .ready then throw (.openGoal s!"load: {repr base.load}")
  let (starts,false) := m.evA (fun _ => none) m.init | throw (.openGoal "initialization fault")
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
    throw (.openGoal (if filtered then "no admitted initial state" else "no initial state"))
  if filtered then
    unless checkGlobalC m (Tree.ofList seen.toList) do
      throw (.openGoal "invalid initial constraint or excluded initial invariant")
  for i in [:limit] do
    let some (v,tail) := queue[i]? | break
    if let some f := diagnose base v then
      return .failure f (← ((v :: tail).mapM encode).mapError Stop.openGoal)
    let (vs,false) := m.evA (Model.env v) m.next | throw (.openGoal "unclassified step fault")
    for w in vs do
      if filtered then
        unless stepOkB m v w do throw (.openGoal "constraint fault or failed invariant on excluded successor")
        unless m.inModel v w == some true do continue
      unless seen.contains w do
        if seen.size >= limit then throw (.cap .successor limit seen.size)
        seen := seen.insert w
        queue := queue.push (w,v :: tail)
  return .closure (← (seen.toList.mapM encode).mapError Stop.openGoal)

def propose (g : _root_.Surface.Graph) (name : String) (limit : Nat) (filtered : Bool) :
    Except Stop Payload := do
  if filtered then
    let some c := produceConstrained g name
      | throw (.refused "expected a final nonempty list of resolved state constraints on an inline model")
    return ← bounded c.base c.model true limit
  unless g.models.contains name do throw (.refused s!"unknown model {name}")
  if g.files.isEmpty || g.files.length > 2 then throw (.refused "unit count")
  let some header := Frame.selectInput g name | throw (.refused "model frame or policy")
  if let .error why := resolveInput g name header then throw (.refused (reprStr why))
  let some s := readSource g name | throw (.refused "unresolved property or assumption")
  let some evidence := derive s | throw (.refused "typing of a resolved declaration or request")
  let c : Checked g name := ⟨s,evidence⟩
  bounded c c.model false limit

def generate (filtered : Bool) : IO Unit := do
  let (raw,g,name) ← input
  let some limit := (← IO.FS.readFile "limit").trimAscii.toString.toNat?
    | throw (IO.userError "invalid state limit")
  let result ← match propose g name limit filtered with
    | .error stop => pure stop.json
    | .ok payload => do
      IO.FS.writeFile "candidate.json" (toJson (⟨raw,name,payload⟩ : Artifact)).compress
      pure (Json.mkObj [("outcome",.str "candidate")])
  IO.FS.writeFile "proposal.json" result.compress

end F0029.Finite.DriverSearch
