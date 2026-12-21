import B1Repeated
namespace B1.Repeated

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 100
theorem batch1024 : batch (rangeGraph% "bounds1024") 1024 = true := by decide +kernel
#print axioms batch1024

end B1.Repeated
