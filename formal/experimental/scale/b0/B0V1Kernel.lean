import Translated
import Shape
import Independent
import Ordinary

namespace F0029.RustSearch.Kernel
open Indexed.Sample
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem established : B0.V1.CheckedPacket B0.V1.contract proposedPacket.1 proposedPacket.2 := by
  have result : proposedPacket.2 = .closure d.rows.length := by decide +kernel
  rw [result]
  exact joined.sourcePacket (c := produced.val) checked reading inputs produced.property
    inventory Indexed.Sample.layout agreement nonempty mapped independent
    (joined.validated inputs shape mapped orderedTree translated independent)

#print axioms established
end F0029.RustSearch.Kernel
