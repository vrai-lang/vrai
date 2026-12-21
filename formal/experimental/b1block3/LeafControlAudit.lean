import LeafOutcomes
import LeafBoundary
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory Lean
set_option maxHeartbeats 64000000

-- Check the actual applications, including their proof dependencies.
-- No executable comparison of recursive hypotheses may enter the proof.
private def structural (root : Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for required in [``Leaf.root,``Strict.call,``Flat.derive,``Leaf.evidence] do
    unless nodes.contains required do throwError "missing {required} in {root}"
  for (m,_) in ← imports env root do
    if [`ScalarSelection,`ScalarSamples].contains m then throwError "point checks in {root}"

run_cmd structural ``Leaf.Controls.minimum
run_cmd structural ``Leaf.Controls.speed
run_cmd structural ``Leaf.Controls.shadow
run_cmd structural ``Leaf.Controls.unused
run_cmd structural ``Leaf.Controls.masked
run_cmd structural ``Leaf.Controls.lesser
run_cmd structural ``Leaf.Controls.choose
run_cmd structural ``Leaf.Controls.alwaysFault
run_cmd structural ``Leaf.Controls.branchFault
run_cmd structural ``Leaf.Controls.shortage
run_cmd requireClean ``Leaf.Controls.order "Leaf.Controls.order"
run_cmd requireClean ``Leaf.Controls.routes "Leaf.Controls.routes"

#print axioms Leaf.Controls.minimum
#print axioms Leaf.Controls.speed
#print axioms Leaf.Controls.shadow
#print axioms Leaf.Controls.unused
#print axioms Leaf.Controls.masked
#print axioms Leaf.Controls.lesser
#print axioms Leaf.Controls.choose
#print axioms Leaf.Controls.alwaysFault
#print axioms Leaf.Controls.branchFault
#print axioms Leaf.Controls.shortage
#print axioms Leaf.Controls.order
#print axioms Leaf.Controls.routes
