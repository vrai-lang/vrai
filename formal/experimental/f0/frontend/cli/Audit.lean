import Verify
import BoundAudit

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
set_option pp.maxSteps 300

-- Rebind the compiled theorem to a second read of the requested graph and name.
example : SourceDraft.Claim (inputGraph% "graph.json") modelName% (Pilot.scope (SourceDraft.omitted Job.context.plan))
    [] Job.context.plan.pending (Pilot.verdict Job.candidate) := Job.verified

open Lean F0029.B0.V1.Inventory in
run_cmd do
  let c ← Pilot.select
  let actual := (Pilot.packet c Job.candidate).compress
  unless actual == (← IO.FS.readFile "packet.json") do throwError "evidence drift"
  let engine := match Pilot.strategy c Job.candidate with
    | "tuple" => ``TupleProof.establishContext
    | "dispatch" => ``TupleProof.Dispatch.establishContext
    | "map" => ``TupleProof.FiniteMap.establishContext
    | _ => ``Frontend.BoundFinite.canonical
  unless (← IO.FS.readFile "candidate.json") == (toJson Job.candidate).compress do
    throwError "candidate changed"
  auditBound ``Job.verified [engine, ``SourceDraft.Claim, ``SourceDraft.fromCanonical,
    ``F0.Canonical.read, ``F0.Canonical.Context.diagnostic, ``F0.Canonical.Reached,
    ``F0.Canonical.Context.path]
  IO.FS.writeFile "audited.json" actual
