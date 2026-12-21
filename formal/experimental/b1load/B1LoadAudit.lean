import B1LoadControls
import B0V1Inventory

open Lean F0029.B0.V1.Inventory B1.V1

-- Inspect compiled proof bodies. Importing the setup API is allowed,
-- but the derivation of the start cannot use preparation or any fixture.
private def inspectLoad (root : Name) (extra absent : List Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for n in [``LoadProof.selected,``LoadProof.signatures,``LoadProof.requests,
      ``LoadProof.generated,``PreLoad.scan,``PreLoad.beforeLoad,``PreLoad.load,
      ``F0029.Frame.selectInput,``SourceSem.readFrame,``SourceSem.load] ++ extra do
    unless nodes.contains n do throwError "missing {n} in {root}"
  for n in [`B1.agrees,`F0029.Finite.ready,`F0029.Machine.produce,
      `SourceSem.checkSafe,`sorryAx] ++ absent do
    if nodes.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`B1LoadControls,`B1GapControls,`B1PreControls,`B1SetupControls,`PourGraph].contains m then
      throwError "fixture {m} in {root}"

run_cmd inspectLoad ``LoadProof.close [] [``SetupProof.prepare,``SetupProof.link]
run_cmd inspectLoad ``LoadProof.linked [``LoadProof.close,``SetupProof.prepare,``SetupProof.link] []

