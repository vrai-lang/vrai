import FlatProducerControls
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``Flat.subtraction "Flat.subtraction"
run_cmd requireClean ``Flat.less "Flat.less"
run_cmd requireClean ``Flat.conditional "Flat.conditional"
run_cmd requireClean ``Flat.branch_read "Flat.branch_read"
run_cmd requireClean ``Flat.derive "Flat.derive"
run_cmd requireClean ``Flat.let_step "Flat.let_step"
run_cmd requireClean ``Flat.root "Flat.root"
run_cmd requireClean ``Flat.paths "Flat.paths"
run_cmd requireClean ``Flat.Controls.arbitrary "Flat.Controls.arbitrary"
run_cmd requireClean ``Flat.Controls.extremes "Flat.Controls.extremes"
run_cmd requireClean ``Flat.Inline.produce "Flat.Inline.produce"
run_cmd requireClean ``Flat.Evidence.infer "Flat.Evidence.infer"
run_cmd requireClean ``Flat.empty "Flat.empty"
run_cmd requireClean ``Flat.Controls.nested_production "Flat.Controls.nested_production"

#print axioms Flat.subtraction
#print axioms Flat.less
#print axioms Flat.conditional
#print axioms Flat.branch_read
#print axioms Flat.derive
#print axioms Flat.let_step
#print axioms Flat.root
#print axioms Flat.paths
#print axioms Flat.Controls.arbitrary
#print axioms Flat.Controls.extremes
#print axioms Flat.Inline.produce
#print axioms Flat.Evidence.infer
#print axioms Flat.empty
#print axioms Flat.Controls.nested_production
