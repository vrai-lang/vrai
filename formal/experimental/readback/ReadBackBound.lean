import ReadBackRules
import ReadBackChecked
import ReadBackPublishTail
import ReadBackPublishZero

namespace F0029.RustSearch.ReadBack
open Scope
namespace Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 14000000
set_option pp.maxSteps 35

theorem tailBound : Bound limits tail.graph tail.call TailTranslation.src.1 := by decide +kernel
theorem zeroBound : Bound limits zero.graph zero.call ZeroTranslation.src.1 := by decide +kernel

theorem tailProjection : BoundProjection tail tailCore TailTranslation.inventory.bound := by
  restoreRequest tail tailCore TailTranslation.ref tailBound

theorem zeroProjection : BoundProjection zero zeroCore ZeroTranslation.inventory.bound := by
  restoreRequest zero zeroCore ZeroTranslation.ref zeroBound

end Tests
end F0029.RustSearch.ReadBack
