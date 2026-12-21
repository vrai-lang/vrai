import CorePlan

namespace F0029.Indexed.Sample
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem exactOrder : planCore.2 = data := by decide +kernel

#print axioms exactOrder
end F0029.Indexed.Sample
