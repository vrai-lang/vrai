import FairPastDecision
import Release

/-! Check the compiled claim against a second read before issuing the exact receipt. -/
open Lean F0.V11 FairPastStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

example : readFair (inputGraph% "graph.json") fairModel% = some fairInput% := FairJob.bound
example : Claim (inputGraph% "graph.json") fairModel% (fairInput% : Input).request FairJob.answer :=
  FairJob.verified

namespace FairJob

def positionOf (o : Occurrence) : Json :=
  Json.mkObj [("position", toJson o.position), ("index", toJson o.index)]

def details (r : FairPastStatementV11.Request) : Json :=
  let instances := r.instances.map fun i => Json.mkObj [
    ("clause", positionOf i.at_), ("strong", toJson i.strong),
    ("names", toJson i.names), ("values", toJson (i.values.map V.toJson))]
  let steps := r.steps.map fun s => Json.mkObj [
    ("position", toJson s.position), ("names", toJson s.names)]
  Json.mkObj [("name", toJson r.name), ("property", positionOf r.place),
    ("written", toJson (r.written.map positionOf)), ("instances", toJson instances),
    ("invariants", toJson r.invariants), ("steps", toJson steps),
    ("refinements", toJson (r.refinements.map fun s => positionOf s.1))]

run_cmd do
  let g ← graphFile "graph.json"
  let m ← IO.FS.readFile "model"
  let tr := (← engineTrace g m "engine.json").reverse
  let evidence : String × List (String × Json) × Name ← match answer with
    | .holds => do
      unless tr.isEmpty do throwError "unexpected trace"
      pure ("verified-full", [], ``positive_sound)
    | .refuted front n l => do
      unless front = tr ∧ tr.length = n + 1 do throwError "prefix drift"
      let .ok (env, ty) := stateType g m | throwError "state type"
      let .ok states := front.mapM (encodeValue env ty) | throwError "state encoding"
      let .ok cycle := lassoReport g m l | throwError "loop encoding"
      pure ("refuted", [("prefix", toJson states), ("at", toJson n), ("lasso", cycle)],
        ``negative_sound)
  let (status, extra, needed) := evidence
  Release.audit ``FairJob.verified [``FairPastStatementV11.Claim, ``readFair, ``complete_sound, needed] []
  let axs ← collectAxioms ``FairJob.verified
  logInfo m!"AXIOMS FairJob.verified {axs.toList}"
  let fields : List (String × Json) := [
    ("statement", "FairPastStatementV11.Claim"), ("request", ← IO.FS.readFile "request"),
    ("model", m), ("status", status), ("duties", details query.request)]
  IO.FS.writeFile "audited.json" (Json.mkObj (fields ++ extra)).compress

end FairJob
