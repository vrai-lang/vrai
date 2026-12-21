import ScalarGlobals
import ScalarPaths
import ScalarPolicy
import ScalarStep
import B0V1Inventory

open B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

run_cmd requireClean ``eligible_iff "eligibility"
run_cmd requireClean ``Aligned.extend "shadow"
run_cmd requireClean ``Aligned.staged "freshness"
run_cmd requireClean ``Aligned.local_path "path"
run_cmd requireClean ``Formed.lookup "global"
run_cmd requireClean ``impl_placement "schedule"
run_cmd requireClean ``crossing "crossing"
run_cmd requireClean ``refuses_off "deadlock-off"
run_cmd requireClean ``keeps_b0 "selection"
run_cmd requireClean ``Common.expression "expression"
run_cmd requireClean ``flags_exact "declaration-order"
run_cmd requireClean ``transition "transition"

#print axioms eligible_iff
#print axioms Aligned.extend
#print axioms Aligned.staged
#print axioms Aligned.local_path
#print axioms Formed.lookup
#print axioms impl_placement
#print axioms crossing
#print axioms refuses_off
#print axioms keeps_b0
#print axioms Common.expression
#print axioms flags_exact
#print axioms transition
