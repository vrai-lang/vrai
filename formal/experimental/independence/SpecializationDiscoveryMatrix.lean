import Observe
import SpecializationDiscoveryEvidence
import SpecializationDiscoveryReferences

/-! Executable differential evidence on unmodified parser exports. This
driver gets only the graph and model name. The existing generator's row
labels, expected results and requests are unavailable to discovery. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Lean (Json toJson)
open F0029.Raw.Provider (specialize)

def actual : Surface.Arg → Except String F0029.Value
  | .mk none (.mk (.int n) _) => pure (.int n)
  | .mk none (.mk (.unary .neg (.mk (.int n) _)) _) => pure (.int (-n))
  | .mk none (.mk (.bool b) _) => pure (.bool b)
  | _ => throw "matrix expects positional literals"

def recordedKey (s : St) (p : Site) : Option String := do
  let some (.fn key) := s.resAt.get? (p.caller,p.path.span.lo,p.path.span.hi) | none
  return key

def results (g : Graph) (s : St) (i : Inventory) (hit : Hit) :
    Except String (Option (Json × Json)) := do
  let o := hit.result
  let r := o.spec i.defs
  let some f := r.owner.methods[o.member]? | throw "missing method"
  let key := r.key f
  unless recordedKey s o.site == some key do throw s!"wrong caller resolution for {key}"
  match evidence g i.defs o with
  | .outside =>
    if [Selector.Arg.int,.nat,.bool].contains r.arg then throw s!"missing scalar {key}"
    return none
  | .refused _ => throw s!"F0029 refused {key}"
  | .emitted q _ code =>
    let args ← o.site.actuals.mapM actual
    let some b := specialize g q | throw s!"missing source body for {key}"
    let some ρ := F0029.Raw.Provider.Controls.arguments b.params args | throw "wrong arity"
    let v := TypedTLA.evalM F0029.cfg .empty (F0029.liftScope F0029.encode ρ) code
    return some (← body s key r.arg.text args, ← result r.arg.text v)

def checkAllocations (i : Inventory) (st : St) : Except String Unit := do
  let .ok (_,pre) := declare.run i.source.start | throw "lost declaration state"
  let offset := pre.types.size
  let planned := i.work.seen.map fun (k,t) =>
    (k,match t with | .def_ n => Ty.def_ (offset+n) | t => t)
  unless st.monoTypes == planned && st.types.size == offset + i.work.count &&
      st.monoDone == (List.range' offset i.work.count).reverse && st.pending.isEmpty do
    throw "allocation order, count or pending work differs"
  for j in i.work.jobs do
    unless st.fnDefs.contains j.key && st.callables.contains j.key do
      throw s!"missing pending method {j.key}"

def matrixRow (g : Graph) (model : String) : Except String Json := do
  let i ← (discover g model).mapError fun e => s!"discovery: {repr e}"
  let .ok run := execute checkDepth i.source.start | throw "production did not complete"
  unless referencesOK i run do throw s!"references: {repr (paths run.callersDone)} vs {repr i.records}, {repr (references run.callersDone)} vs {repr i.edges}"
  let st ← Pipeline.Surface.Front.run g model
  checkAllocations i st
  let answers ← i.hits.mapM (results g st i)
  let (bodies,provider) := answers.filterMap id |>.unzip
  return Json.mkObj [("current",← current st),("bodies",toJson bodies),
    ("provider",toJson provider),("occurrences",toJson i.hits.length),
    ("visits",toJson i.requests.length),("jobs",toJson i.work.jobs.length)]

def matrix : IO Unit := do
  IO.FS.withFile "discovered.jsonl" .write fun h => do
    for line in ← IO.FS.lines "graphs.jsonl" do
      let row ← IO.ofExcept (Json.parse line)
      let g ← IO.ofExcept (do decodeGraph (← fld row "graph"))
      let name ← IO.ofExcept (do (← fld row "model").getStr?)
      match matrixRow g name with
      | .ok result => h.putStrLn result.compress
      | .error msg => throw (IO.userError s!"{g.entry}: {msg}")

/-- Discovery does not establish caller typing. An error before the first
call must survive the production continuation even with a valid catalog. -/
def invalidCaller : IO Unit := do
  let row ← IO.ofExcept (Json.parse (← IO.FS.readFile "qualified/invalid.json"))
  let g ← IO.ofExcept (decodeGraph row)
  let .ok i := discover g "m" | throw (IO.userError "missing syntactic inventory")
  unless i.hits.length == 3 && i.work.count == 2 do
    throw (IO.userError "incomplete syntactic inventory")
  let .error msg := Pipeline.Surface.Front.run g "m"
    | throw (IO.userError "invalid caller checked")
  unless msg == "expected `Bool`, found `Int`" do throw (IO.userError msg)
  IO.println s!"Three syntactic occurrences, rejected caller: {msg}"

end Independence.Discovery
