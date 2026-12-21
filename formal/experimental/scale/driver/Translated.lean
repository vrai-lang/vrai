import Loaded
import Mapping

namespace F0029.Indexed.Sample
open Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem translated : Finite.accepts inputs.core (.closure (Tree.ofList data)) = true :=
  by decide +kernel

#print axioms translated
end F0029.Indexed.Sample
