import F0Discharge

namespace F0
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

#time theorem direct_safe : Safe (graph .direct) "probe" := by prove_scalar
#time theorem methods_safe : Safe (graph .methods) "probe" := by prove_scalar

-- These graphs request only lower and upper. The separate proof input
-- supplies the entire induction candidate without adding a source slot.
def strengthening : List Test := [.bounds 0 2, .omit 1]

#time theorem direct_strengthened : Safe (graph .direct .weak) "probe" := by
  prove_scalar_with (some strengthening)
#time theorem methods_strengthened : Safe (graph .methods .weak) "probe" := by
  prove_scalar_with (some strengthening)

end F0
