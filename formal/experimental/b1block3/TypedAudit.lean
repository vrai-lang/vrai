import TypedLet
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``Typed.path "Typed.path"
run_cmd requireClean ``Typed.extend "Typed.extend"
run_cmd requireClean ``Typed.staged "Typed.staged"
run_cmd requireClean ``Parameters.signature "Parameters.signature"
run_cmd requireClean ``Parameters.typed "Parameters.typed"
run_cmd requireClean ``Parameters.scalarNames "Parameters.scalarNames"
run_cmd requireClean ``Typed.bindOne "Typed.bindOne"
run_cmd requireClean ``push_names "push_names"
run_cmd requireClean ``missing_type "missing_type"

#print axioms Typed.path
#print axioms Typed.extend
#print axioms Typed.staged
#print axioms Parameters.signature
#print axioms Parameters.typed
#print axioms Parameters.scalarNames
#print axioms Typed.bindOne
#print axioms push_names
#print axioms missing_type
