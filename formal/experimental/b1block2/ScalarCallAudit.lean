import ScalarRoom
import ScalarSamples
import B0V1Inventory

open B1.V1.Strict F0029.B0.V1.Inventory

set_option maxHeartbeats 64000000
run_cmd requireClean ``call "strict-call"
run_cmd requireClean ``runs "actual-list"
run_cmd requireClean ``prefix_fault "strict-prefix"
run_cmd requireClean ``reached_fault "strict-fault"
run_cmd requireClean ``root_room "root-room"
run_cmd requireClean ``call_room "call-room"
run_cmd requireClean ``checked "checked-call"
run_cmd requireClean ``B1.V1.Tests.Calls.exercise "call-sample"

#print axioms call
#print axioms runs
#print axioms prefix_fault
#print axioms reached_fault
#print axioms root_room
#print axioms call_room
#print axioms checked
#print axioms B1.V1.Tests.Calls.exercise
