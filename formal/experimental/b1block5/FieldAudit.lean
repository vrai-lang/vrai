import FieldControls
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``Receiver.Schema.pack "Receiver.Schema.pack"
run_cmd requireClean ``Receiver.Scope.hidden "Receiver.Scope.hidden"
run_cmd requireClean ``Receiver.Rel.staged "Receiver.Rel.staged"
run_cmd requireClean ``Receiver.extend "Receiver.extend"
run_cmd requireClean ``Receiver.isolated "Receiver.isolated"
run_cmd requireClean ``Receiver.Result.infer "Receiver.Result.infer"
run_cmd requireClean ``Receiver.Rel.readField "Receiver.Rel.readField"
run_cmd requireClean ``Receiver.Rel.derive "Receiver.Rel.derive"
run_cmd requireClean ``Receiver.Tests.positions "Receiver.Tests.positions"
run_cmd requireClean ``Receiver.Tests.wrongValue "Receiver.Tests.wrongValue"
run_cmd requireClean ``Receiver.Tests.missing "Receiver.Tests.missing"
run_cmd requireClean ``Receiver.Tests.shadow "Receiver.Tests.shadow"

#print axioms Receiver.Schema.pack
#print axioms Receiver.Scope.hidden
#print axioms Receiver.Rel.staged
#print axioms Receiver.extend
#print axioms Receiver.isolated
#print axioms Receiver.Result.infer
#print axioms Receiver.Rel.readField
#print axioms Receiver.Rel.derive
#print axioms Receiver.Tests.positions
#print axioms Receiver.Tests.wrongValue
#print axioms Receiver.Tests.missing
#print axioms Receiver.Tests.shadow
