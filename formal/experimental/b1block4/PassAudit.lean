import PassLookup
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``Pass.frame "Pass.frame"
run_cmd requireClean ``Pass.loaded "Pass.loaded"
run_cmd requireClean ``Pass.source "Pass.source"
run_cmd requireClean ``Pass.Source.room "Pass.Source.room"
run_cmd requireClean ``Pass.walk "Pass.walk"
run_cmd requireClean ``Pass.once "Pass.once"
run_cmd requireClean ``Pass.Built.lookup "Pass.Built.lookup"
run_cmd requireClean ``Pass.Built.reorder "Pass.Built.reorder"
run_cmd requireClean ``Pass.production "Pass.production"
run_cmd requireClean ``Pass.aligned "Pass.aligned"

#print axioms Pass.frame
#print axioms Pass.loaded
#print axioms Pass.source
#print axioms Pass.Source.room
#print axioms Pass.walk
#print axioms Pass.once
#print axioms Pass.Built.lookup
#print axioms Pass.Built.reorder
#print axioms Pass.production
#print axioms Pass.aligned
