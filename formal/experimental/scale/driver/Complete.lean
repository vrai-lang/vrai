import Translated
import Shape
import Independent

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- The driver's exact components type. Production acceptance and alignment
-- remain separate. This diagnostic does not import Run or issue any claim.
theorem checked : Kernel.Components Kernel.capture.1 Kernel.capture.2.1 Kernel.capture.2.2 := by
  have result : Kernel.capture.2.2 = .closure d.rows.length := by decide +kernel
  rw [result]
  exact ⟨inputs, agreement, joined.validated inputs shape mapped exactTree translated independent⟩

#print axioms checked
end F0029.Indexed.Sample
