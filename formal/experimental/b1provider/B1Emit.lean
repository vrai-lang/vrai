import B1Provider
import B0V1Inventory
import Lean.Util.CollectAxioms

/- Second phase of the same attempt. Import only a successfully compiled,
   fresh B1Provider. No reading or reclassification of a replacement packet. -/
namespace B1.V1.Scheduled.Provider
open Lean (Json toJson)
open F0029.B0.V1.Inventory

set_option Elab.async false
set_option maxHeartbeats 64000000

private def result : Report → Json
  | .closure n => Json.mkObj [("kind",.str "closure"),("entries",toJson n)]
  | .invariant t => Json.mkObj [("kind",.str "invariant"),("name",.str t.name),
      ("occurrence",toJson t.occurrence),("slot",toJson t.slot),("traceStates",toJson t.traceStates)]

private def render (s : Stage) : Json :=
  Json.mkObj [("schema",.str "vrai.rust-search-claim/3"),("contract",.str contract),
    ("input",.str s.input),("run",.str s.read.packet.id.run),("model",.str s.read.packet.id.model),
    ("result",result s.read.result)]

-- A failing declaration can leave a sorry in the elaborator's environment.
-- Check the actual proof closure before any output, including the ordinary
-- checker, both quotations and the source verdict.
run_cmd do
  let env ← Lean.getEnv
  let used ← constants env ``verdict
  for n in [``verified,``Verified.verdict,``Kernel.establish,``confirmed,``unchanged,
            ``first,``second,``ordinary,``B1Feas.worklist,``B1.OrdinaryProof.mark,
            ``CertifiedRun.continuationFree,``Named.four,``RowAdapter.bridge,``Cover.checked] do
    unless used.contains n do throwError "missing provider proof dependency {n}"
  for ax in ← Lean.collectAxioms ``verdict do
    unless [``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected provider axiom {ax}"
  for n in [``validate,`B1.Named.check,`B1.V1.Leaf.Covered,`B1.V1.Receiver.Batch.walk] do
    if used.contains n then throwError "unexpected runtime or fixture dependency {n}"
  for n in used.toList do
    if legacy n then throwError "legacy constant {n}"
  for m in env.header.moduleNames do
    if legacy m then throwError "legacy import {m}"
  Lean.logInfo m!"provider checked {used.size} constants and {env.header.moduleNames.size} imports"
  -- Echo exactly the bytes quoted in the proof. The parent compares these
  -- with its original before accepting the digest and the typed response.
  for path in ["checked.packet","proposal.json"] do
    if ← System.FilePath.pathExists path then throwError "reused provider output"
  IO.FS.writeBinFile "checked.packet" second.read.raw.toUTF8
  IO.FS.writeFile "proposal.json" (render second).compress

end B1.V1.Scheduled.Provider
