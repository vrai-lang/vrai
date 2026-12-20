import SpecializationDiscoveryGate

/-! One unlabelled parser export. The host judges the three versions only
after their individual outcomes have been written. No inventory input. -/
namespace Independence.Discovery.Sealed
open Surface Check General
open Lean (Json toJson)

private def diagnosticJson (d : Diag) : Json :=
  Json.mkObj [("message",toJson d.msg),("file",toJson d.file),
    ("lo",toJson d.span.lo),("hi",toJson d.span.hi)]

private def outcome (tag : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("outcome",toJson tag) :: fields)

private def report : Except Gap Outcome → Json
  | .ok (.accepted i r) => outcome "accepted" [
      ("occurrences",toJson i.hits.length),("visits",toJson i.requests.length),
      ("allocations",toJson i.work.count),("jobs",toJson i.work.jobs.length),
      ("first",toJson r.first.polls.length),("second",toJson r.second.polls.length)]
  | .ok (.rejected d) => outcome "rejected" [("diagnostic",diagnosticJson d)]
  | .ok (.exhausted (.checker d)) => outcome "exhausted" [("diagnostic",diagnosticJson d)]
  | .ok (.exhausted .first) => outcome "exhausted" [("resource",toJson "first")]
  | .ok (.exhausted .second) => outcome "exhausted" [("resource",toJson "second")]
  | .ok (.exhausted .traversal) => outcome "exhausted" [("resource",toJson "traversal")]
  | .error (.outside .unsupported) => outcome "unsupported"
  | .error (.outside why) => outcome "outside" [("reason",toJson (reprStr why))]
  | .error why => outcome "mismatch" [("reason",toJson (reprStr why))]

private def provider (g : Graph) (s : St) (i : Inventory) (h : Hit) : Json :=
  match evidence g i.defs h.result with
  | .outside => outcome "outside"
  | .refused _ => outcome "refused"
  | .emitted .. =>
    match h.result.site.actuals.mapM actual with
    | .error _ => outcome "emitted"
    | .ok _ =>
      match results g s i h with
      | .ok (some (prod,scalar)) =>
        outcome "evaluated" [("production",prod),("provider",scalar)]
      | .ok none => outcome "error"
      | .error msg => outcome "error" [("reason",toJson msg)]

/-- Submission coverage only. Use the already resolved settings, never a
second model reader or an author-supplied list of roots. -/
private def roots (s : St) : List String :=
  s.model.entries.flatMap fun
    | .set _ e _ => (listOf e).filterMap fun x => do
      let .path p := x.k | none
      let (key,_) ← (inUnit 0 (qualify p)).run s |>.toOption
      return key
    | _ => []

private def site (g : Graph) (s : St) (i : Inventory) (h : Hit) : Json :=
  let p := h.result.site
  let r := h.result.spec i.defs
  let used := (roots s).contains h.visit.enclosing
  let free := s.units[p.caller]!.file.items.any fun
    | .fn f => f.kind == .fn && s.units[p.caller]!.pre ++ f.name.text == h.visit.enclosing
    | _ => false
  Json.mkObj [("caller",toJson h.visit.enclosing),("unit",toJson p.caller),
    ("selected",toJson used),("uncalled",toJson (free && !used)),
    ("lo",toJson p.span.lo),("hi",toJson p.span.hi),("probe",toJson h.visit.probe),
    ("owner",toJson r.owner.key),("arguments",toJson r.shown),
    ("method",toJson p.member.text),("key",toJson (h.key i.defs)),
    ("scalar",provider g s i h)]

private def job (s : St) (j : Job) : Json :=
  let result := match translate s j.key 1000 with
    | .ok code => outcome "translated" [("code",toJson (reprStr code))]
    | .error msg => outcome "error" [("reason",toJson msg)]
  Json.mkObj [("key",toJson j.key),("slot",toJson j.slot),("translation",result)]

/-- Avoid running a state-space search on an arbitrary submitted system.
The matrix observer applies only to a single integer stuttering or refusing. -/
private def observeModel (s : St) : Json := Id.run do
  let t ← match Pipeline.Surface.Tr.trModel s with
    | .ok t => pure t
    | .error msg => return outcome "translationError" [("reason",toJson msg)]
  let (states,fault) := t.M.evA (fun _ => none) t.M.init
  if fault then return outcome "fault"
  let [.int n] := states | return outcome "outside"
  let (next,err) := t.M.evA (Pipeline.Model.env (.int n)) t.M.next
  if err then return outcome "stepFault" [("initial",toJson n)]
  unless next.isEmpty || next == states do return outcome "outside"
  match current s with
  | .error msg => return outcome "inconclusive" [("reason",toJson msg)]
  | .ok v => return outcome "observed" [("result",v),("refused",toJson next.isEmpty)]

def run : IO Unit := do
  let graph ← IO.ofExcept (Json.parse (← IO.FS.readFile "graph.json"))
  let g ← IO.ofExcept (decodeGraph graph)
  let name ← IO.FS.readFile "model.txt"
  let production := match checkModelInfo g name true false with
    | .ok _ => outcome "accepted"
    | .error d => outcome "rejected" [("diagnostic",diagnosticJson d)]
  let answer := assess g name
  IO.FS.writeFile "assessment.json" (Json.mkObj [("production",production),
    ("budget",toJson checkDepth),("discovery",report answer)]).compress
  if let .ok (.accepted i r) := answer then
    let s := r.recording
    IO.FS.writeFile "observations.json" (Json.mkObj [
      ("sites",toJson (i.hits.map (site g s i))),
      ("jobs",toJson (i.work.jobs.map (job s))),
      ("model",observeModel s)]).compress

end Independence.Discovery.Sealed

#eval Independence.Discovery.Sealed.run
