import Verify
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory in
run_cmd do
  unless (← IO.FS.readFile "candidate.json") == (toJson Job.witness).compress do
    throwError "witness drift"
  for root in [``Job.verified, ``SourceDraft.Claim, ``SourceDraft.recover_full,
      ``SourceDraft.empty_constraints, ``SourceDraft.full_iff, ``SourceDraft.fromGraph,
      ``SourceDraft.checkedGraph] do
    let axs ← collectAxioms root
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError "unexpected axiom {root} {axs}"
    logInfo m!"AUDIT {root} {axs}"
    if root != ``SourceDraft.Claim then requireClean root root.toString
  let used ← constants (← getEnv) ``Job.verified
  for n in [``SourceDraft.Claim, ``SourceDraft.v2, ``SourceDraft.fromGraph,
      ``SourceSem.checkSafe_sound, ``SourceSem.checkViolation_sound] do
    unless used.contains n do throwError "missing dependency {n}"
  for n in [``Frontend.Finite.propose,``SourceSem.reach,``SourceSem.findTrace,
      ``SourceSem.explore,``SourceSem.search] do
    if used.contains n then throwError "search dependency {n}"
