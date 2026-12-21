import ChainOutcomes
import ChainCross
import ChainRefusals
import B0V1Inventory

open Lean B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

-- Follow the imported proof terms as well as declaration types and
-- definition bodies. Every application must reach both structural passes.
private def application (root : Name) (result : Bool := false) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  let required := [``Pass.chain,``Pass.atTail,``Pass.prepare,``Pass.Use.descend,
    ``Pass.Prepared.invoke,``Leaf.call,``Strict.call,``Flat.derive,``Pass.Built.compile,
    ``Pass.walk,``Pass.production,``Pass.finish,``Pass.Built.reorder,``Pass.Prepared.listed]
  for name in required ++ (if result then [``Pass.Chain.execution] else []) do
    unless nodes.contains name do throwError "missing {name} in {root}"
  for name in [``Leaf.root,`F0029.Machine.readSource] do
    if nodes.contains name then throwError "unexpected {name} in {root}"
  for (m,_) in ← imports env root do
    if [`LeafGraphs,`ScalarSelection,`ScalarSamples].contains m then
      throwError "sample dependency {m} in {root}"

run_cmd application ``Pass.Tests.implFirst
run_cmd application ``Pass.Tests.implLast
run_cmd application ``Pass.Tests.faultChain
run_cmd application ``Pass.Tests.frontBelow
run_cmd application ``Pass.Tests.backBelow
run_cmd application ``Pass.Tests.strictBelow
run_cmd application ``Pass.Tests.frontResult true
run_cmd application ``Pass.Tests.backResult true
run_cmd application ``Pass.Tests.reachedAndMasked true
run_cmd application ``Pass.Tests.distinctCharges
run_cmd application ``Pass.Tests.equalCharges
run_cmd requireClean ``Pass.Tests.boundary "Pass.Tests.boundary"
run_cmd requireClean ``Pass.Tests.readerDepth "Pass.Tests.readerDepth"
run_cmd requireClean ``Pass.Tests.shortage "Pass.Tests.shortage"
run_cmd requireClean ``Pass.Tests.orderRefusals "Pass.Tests.orderRefusals"
run_cmd requireClean ``Pass.Tests.duplicateRefusals "Pass.Tests.duplicateRefusals"

#print axioms Pass.Tests.implFirst
#print axioms Pass.Tests.implLast
#print axioms Pass.Tests.faultChain
#print axioms Pass.Tests.frontBelow
#print axioms Pass.Tests.backBelow
#print axioms Pass.Tests.strictBelow
#print axioms Pass.Tests.frontResult
#print axioms Pass.Tests.backResult
#print axioms Pass.Tests.reachedAndMasked
#print axioms Pass.Tests.distinctCharges
#print axioms Pass.Tests.equalCharges
#print axioms Pass.Tests.boundary
#print axioms Pass.Tests.readerDepth
#print axioms Pass.Tests.shortage
#print axioms Pass.Tests.orderRefusals
#print axioms Pass.Tests.duplicateRefusals
