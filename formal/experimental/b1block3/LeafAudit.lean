import LeafCall
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``Leaf.Valid.compile "Leaf.Valid.compile"
run_cmd requireClean ``Leaf.Inputs.build "Leaf.Inputs.build"
run_cmd requireClean ``Leaf.evidence "Leaf.evidence"
run_cmd requireClean ``Leaf.measured "Leaf.measured"
run_cmd requireClean ``Leaf.call "Leaf.call"
run_cmd requireClean ``Leaf.root "Leaf.root"

#print axioms Leaf.Valid.compile
#print axioms Leaf.Inputs.build
#print axioms Leaf.evidence
#print axioms Leaf.measured
#print axioms Leaf.call
#print axioms Leaf.root
