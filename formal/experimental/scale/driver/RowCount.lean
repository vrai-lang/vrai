import Attach

namespace F0029.Indexed.Sample
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem nonempty : d.rows ≠ [] := by decide +kernel
theorem counted : d.rows.length = packet.distinct := by decide +kernel

#print axioms nonempty
#print axioms counted
end F0029.Indexed.Sample
