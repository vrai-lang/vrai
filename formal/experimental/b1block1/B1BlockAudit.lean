import B0V1Inventory
import B1Named

open F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000
run_cmd requireClean ``B1.accepts_sound "cross"
run_cmd requireClean ``B1.Fuel.fixed "fixed"
run_cmd requireClean ``B1.Fuel.compared "compared"
run_cmd requireClean ``B1.Named.required "required"
run_cmd requireClean ``B1.Named.check_refuses "refuses"
run_cmd requireClean ``B1.Named.finite_refuses "finite"
#print axioms B1.accepts_sound
#print axioms B1.Agreement.generated
#print axioms B1.Agreement.named
#print axioms B1.Lex.extend_sound
#print axioms B1.Fuel.fixed
#print axioms B1.Fuel.compared
#print axioms B1.Named.required
#print axioms B1.Named.check_refuses
#print axioms B1.Named.finite_refuses
#print axioms B1.Named.machine_fault
