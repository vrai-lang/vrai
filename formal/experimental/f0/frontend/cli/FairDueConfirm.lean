import FairDueReview
import Release

/-! Fresh release against the original graph, named states and ordinary cut.
The proposed history and candidate are never used to select the request. -/
namespace DueRelease
open Lean F0.V11 FairDeadlineStatementV11 F0029.B0.V1.Inventory
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

-- Lean resets the message log at each top-level command. Elaborate the
-- entire confirmation synchronously in one command so release sees errors
-- even from an unrelated earlier declaration.
elab "#due_release" cmds:command* "#end_due_release" : command => do
  if (← getRef).hasMissing then throwError "incomplete deadline confirmation"
  for cmd in cmds do
    Lean.Elab.Command.elabCommand cmd

#due_release
def fresh : IO Selection := do
  let g ← graphFile "graph.json"
  let j ← fileJson "selection.json"
  let .ok m := j.getObjValAs? String "model" | throw (.userError "missing model")
  let tr := (← engineTrace g m "selection.json").reverse
  match DueJob.selectionOf j tr with
  | .ok s => return s
  | .error e => throw (.userError e)

def original : Surface.Graph := inputGraph% "graph.json"
def selected : Selection := by_elab return toExpr (← fresh)
def candidate : FairDueSeal.Candidate := by_elab
  match DueJob.candidateOf (← fresh) (← fileJson "due.json") with
  | .ok c => return toExpr c
  | .error e => throwError "{e}"

example : DueJob.evidence = candidate := kernel_rfl%
example : readDeadline original selected.model = some DueJob.reading := kernel_rfl%
example : Claim original selected (DueJob.reading.bind original selected) DueJob.evidence.outcome :=
  DueJob.verified

def positionOf (o : Occurrence) : Json :=
  Json.mkObj [("position", toJson o.position), ("index", toJson o.index)]

def details (y : FairDeadlineStatementV11.Reading) : Json :=
  let r := y.input.request
  let instances := r.instances.map fun i => Json.mkObj [
    ("clause", positionOf i.at_), ("strong", toJson i.strong),
    ("names", toJson i.names), ("values", toJson (i.values.map V.toJson))]
  let steps := r.steps.map fun s => Json.mkObj [
    ("position", toJson s.position), ("names", toJson s.names)]
  Json.mkObj [("name", toJson r.name), ("property", positionOf r.place),
    ("entry", toJson [y.written.site.entry.1, y.written.site.entry.2]),
    ("bound", toJson r.k), ("predicates", toJson [r.p, r.q]),
    ("written", toJson (r.written.map positionOf)), ("instances", toJson instances),
    ("invariants", toJson r.invariants), ("steps", toJson steps),
    ("refinements", toJson (r.refinements.map fun p => positionOf p.1))]

run_cmd do
  let g ← graphFile "graph.json"
  unless toExpr g == toExpr DueJob.subject do throwError "deadline graph drift"
  let s ← fresh
  let .ok c := DueJob.candidateOf s (← fileJson "due.json") | throwError "invalid evidence"
  unless toExpr c == toExpr DueJob.evidence do throwError "deadline evidence drift"
  let some y := readDeadline g s.model | throwError "unsupported deadline"
  let out := DueJob.evidence.outcome
  unless s = DueJob.choice ∧ out.ordinary y.input.place = s.ordinary do
    throwError "ordinary selection drift"
  let result : String × Json ← match out with
    | .holds => pure ("verified-full", .null)
    | .refuted front t far l => do
      let .ok (env, ty) := stateType g s.model | throwError "state type"
      let .ok states := front.mapM (encodeValue env ty) | throwError "state encoding"
      let .ok cycle := lassoReport g s.model l | throwError "loop encoding"
      pure ("refuted", Json.mkObj [("prefix", toJson states), ("t", toJson t),
        ("far", toJson far), ("lasso", cycle)])
  let root := ``DueJob.verified
  Release.audit root [``FairDeadlineStatementV11.Claim, ``readDeadline, ``FairDeadlineStatementV11.Reading.bind,
    ``FairDueSeal.check, ``FairDueSeal.check_sound, ``FairDueSeal.Candidate.validate_sound,
    ``FairDeadlineCert.complete_sound, ``FairDeadlineCert.positive_sound,
    ``FairDeadlineCert.negative_checked] []
  let env ← getEnv
  let banned := [`FairDuePropose, `FairDueBuild, `DeadlineSearch, `MissLasso]
  for (home, _) in ← imports env root do
    if banned.contains home then throwError "proposal import {home}"
  for n in ← constants env root do
    let home ← owner env n
    if banned.contains home || [`DueJob.selectionOf, `DueJob.literalSelection,
        `DueJob.candidateOf, `F0.V11.FairDueBuild, `F0.V11.MissLasso].any (·.isPrefixOf n) then
      throwError "proposal or decoder dependency {n}"
  let axs ← collectAxioms root
  logInfo m!"AXIOMS DueJob.verified {axs.toList}"
  let receipt := Json.mkObj [("statement", "FairDeadlineStatementV11.Claim"),
    ("request", ← IO.FS.readFile "request"), ("model", s.model),
    ("evidence", ← IO.FS.readFile "evidence"), ("status", result.1), ("duties", details y), ("miss", result.2)]
  if (← get).messages.hasErrors then throwError "deadline confirmation failed"
  IO.FS.writeFile "audited.json" receipt.compress
#end_due_release

end DueRelease
