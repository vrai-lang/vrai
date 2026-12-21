import PassChain
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``Pass.Prepared.invoke "Pass.Prepared.invoke"
run_cmd requireClean ``Pass.Prepared.compile "Pass.Prepared.compile"
run_cmd requireClean ``Pass.Built.unique "Pass.Built.unique"
run_cmd requireClean ``Pass.Built.compile "Pass.Built.compile"
run_cmd requireClean ``Pass.Prepared.listed "Pass.Prepared.listed"
run_cmd requireClean ``Pass.chain "Pass.chain"
run_cmd requireClean ``Pass.Chain.execution "Pass.Chain.execution"

#print axioms Pass.Prepared.invoke
#print axioms Pass.Prepared.compile
#print axioms Pass.Built.unique
#print axioms Pass.Built.compile
#print axioms Pass.Prepared.listed
#print axioms Pass.chain
#print axioms Pass.Chain.execution
