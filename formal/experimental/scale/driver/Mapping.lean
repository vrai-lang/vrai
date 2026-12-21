import Attach

namespace F0029.Indexed.Sample
open Pipeline RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

noncomputable def states := (sourceRows packet.program d.rows).getD []
theorem mapped : sourceRows packet.program d.rows = some states := by decide +kernel

noncomputable def data := ordered (coreRows packet.program d.rows)
theorem exactTree : (Tree.ofList data).toList = data := by decide +kernel

#print axioms mapped
#print axioms exactTree
end F0029.Indexed.Sample
