import StatefulProof
import Release

/-! Re-read the request after importing the finished proof. Only this
module writes a supplemental result. The driver also checks the IR names. -/
open Lean PreconditionJob StatefulAssumptionStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem rebound : Claim (inputGraph% "graph.json") selectedModel% orderedList% firstFalse% :=
  PreconditionJob.checked

#print axioms PreconditionJob.checked
#print axioms claim_source
#print axioms claim_first
#print axioms claim_fixed
#print axioms claim_some
#print axioms claim_no_states

run_cmd do
  let some (.thmInfo binding) := (← getEnv).find? ``rebound | throwError "missing request binding"
  unless binding.value.getUsedConstants.contains ``PreconditionJob.checked do
    throwError "request not bound to precondition proof"
  Release.audit ``PreconditionJob.checked [``Claim, ``certify, ``stopped, ``recover,
    ``EmptyInitStatementV11.loader, ``F0.V11.prepare, ``F0.V11.canonical, ``F0.V11.environment,
    ``F0.V11.bindFrom, ``F0.V11.linkModel, ``F0.V11.AssumeContext.judge_sound,
    ``F0.V11.AssumeContext.gives_loader, ``F0.V11.loadWith, ``F0.V11.readC]
    [``F0.V11.readA, ``SourceStatementV11.Claim, ``AssumeStatementV11.Claim]
  for n in [``claim_fixed, ``claim_some, ``claim_source, ``claim_first, ``claim_no_states] do
    Release.audit n [] []
  let (_, as, i) ← candidate
  let some a := as[i]? | throwError "missing false occurrence"
  let entries := as.map fun x => Json.mkObj [("position", toJson x.at_.position),
    ("index", toJson x.at_.index), ("name", toJson x.name), ("function", toJson x.pred)]
  let packet := Json.mkObj [("statement", "StatefulAssumptionStatementV11.Claim"),
    ("model", ← IO.FS.readFile "model"), ("request", ← IO.FS.readFile "request"),
    ("assumptions", toJson entries), ("index", toJson i), ("name", toJson a.name),
    ("position", toJson a.at_.position)]
  IO.FS.writeFile "audited.json" packet.compress
