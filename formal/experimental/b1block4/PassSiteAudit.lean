import PassGraph
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory Lean
set_option maxHeartbeats 64000000

run_cmd requireClean ``Pass.Recorded.valid "Pass.Recorded.valid"
run_cmd requireClean ``Pass.Source.buildLeaves "Pass.Source.buildLeaves"
run_cmd requireClean ``Pass.site "Pass.site"
run_cmd requireClean ``Pass.Use.descend "Pass.Use.descend"
run_cmd requireClean ``Pass.prepare "Pass.prepare"
run_cmd requireClean ``Pass.Ordered.charge "Pass.Ordered.charge"
run_cmd requireClean ``Pass.atTail "Pass.atTail"
run_cmd requireClean ``Pass.Example.staticInputs "Pass.Example.staticInputs"
-- Keep the demonstration on the generic prefix and budget proofs.
-- Checking a complete plan or a fabricated pair of roots would bypass them.
run_cmd do
  let root := ``Pass.Example.implFirst
  requireClean root "Pass.Example.implFirst"
  let env ← getEnv
  let nodes ← constants env root
  for required in [``Pass.atTail,``Pass.source,``Pass.Source.buildLeaves,``Pass.walk,
      ``Leaf.Valid.compile,``Pass.prepare,``Pass.site,``Pass.Ordered.charge,
      ``Pass.Built.lookup,``Pass.Source.lookup,``Pass.Use.descend] do
    unless nodes.contains required do throwError "missing {required} in {root}"
  for forbidden in [``Leaf.root,`F0029.Machine.readSource] do
    if nodes.contains forbidden then throwError "unexpected {forbidden} in {root}"
  for (m,_) in ← imports env root do
    if [`LeafGraphs,`ScalarSelection,`ScalarSamples].contains m then
      throwError "sample dependency {m} in {root}"
run_cmd requireClean ``Pass.Example.nonroot "Pass.Example.nonroot"
run_cmd requireClean ``Pass.Example.actual "Pass.Example.actual"
run_cmd requireClean ``Pass.Example.boundary "Pass.Example.boundary"

#print axioms Pass.Recorded.valid
#print axioms Pass.Source.buildLeaves
#print axioms Pass.site
#print axioms Pass.Use.descend
#print axioms Pass.prepare
#print axioms Pass.Ordered.charge
#print axioms Pass.atTail
#print axioms Pass.Example.staticInputs
#print axioms Pass.Example.implFirst
#print axioms Pass.Example.nonroot
#print axioms Pass.Example.actual
#print axioms Pass.Example.boundary
