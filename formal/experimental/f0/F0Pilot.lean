import F0Discharge

namespace F0
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

#time theorem direct_safe : Safe (graph .direct) "probe" := by prove_scalar
#time theorem methods_safe : Safe (graph .methods) "probe" := by prove_scalar

end F0
