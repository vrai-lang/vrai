import Verify
import B0V1Inventory
import Lean.Util.CollectAxioms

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
  let root := ``Job.verified
  let axs ← collectAxioms root
  unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError "unexpected axiom {axs}"
  logInfo m!"axioms {axs}"
  requireClean root "verified"
  let used ← constants (← getEnv) root
  let engine := match Pilot.strategy c with
    | "tuple" => ``TupleProof.establishContext
    | "dispatch" => ``TupleProof.Dispatch.establishContext
    | "map" => ``TupleProof.FiniteMap.establishContext
    | _ => ``Frontend.BoundFinite.canonical
  for n in [engine,``SourceDraft.Claim,``SourceDraft.fromCanonical,``F0.Canonical.read] do
    unless used.contains n do throwError "missing {n}"
  for n in [``SourceSem.load,``SourceSem.readFrame,``F0.Loading.read,``SemSystemV2.lower,
      ``Frontend.BoundFinite.propose,``Frontend.Finite.propose,``Frontend.Expanded.propose,
      ``Frontend.Expanded.search,``SourceSem.reach,``SourceSem.findTrace,``SourceSem.search,
      ``SourceSem.explore] do
    if used.contains n then throwError "unexpected reader or search {n}"
  IO.FS.writeFile "audited.json" actual
