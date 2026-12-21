import B0V1Inventory
import B0RowProbe
import B1RowProbe
import B1Exact

-- Inspect the compiled subjects, outside their own import graphs.
open F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000
run_cmd requireClean ``B1Feas.die_operational "die"
run_cmd requireClean ``B1Feas.comparison "comparison"
run_cmd requireClean ``B1Feas.Rows.fromComparison "profile"
run_cmd requireClean ``B1Feas.Rows.fromInputs "original"
#print axioms B1Feas.Rows.closure
#print axioms B1Feas.Rows.named
#print axioms B1Feas.Rows.fromInputs
#print axioms B1Feas.Rows.fromComparison
