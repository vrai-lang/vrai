import PacketInput

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

noncomputable def states := (sourceRows packet.program d.rows).getD []
theorem mapped : sourceRows packet.program d.rows = some states := by decide +kernel

#print axioms mapped
end F0029.Indexed.Sample
