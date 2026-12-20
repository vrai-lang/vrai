import ReadBackRules
import ReadBackChecked
import ReadBackTranslateTail
import ReadBackTranslateZero

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline Pipeline.Surface Pipeline.Lowering

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

attribute [local cbv_eval] Alias.renameA.eq_def Alias.eliminate.eq_def Alias.eliminateList.eq_def

def tailNormal : Normal TailTranslation.candidate := by proveNormal
def zeroNormal : Normal ZeroTranslation.candidate := by proveNormal

def tailTranslated : Translated tailInput.admitted TailTranslation.candidate where
  agreement := tailAgreement
  full := TailTranslation.full.val
  produced := by rw [TailTranslation.exactState]; exact TailTranslation.full.property
  accepted := TailTranslation.accepted
  same := TailTranslation.same
  lowered := by replayLowering tailNormal

def zeroTranslated : Translated zeroInput.admitted ZeroTranslation.candidate where
  agreement := zeroAgreement
  full := ZeroTranslation.full.val
  produced := by rw [ZeroTranslation.exactState]; exact ZeroTranslation.full.property
  accepted := ZeroTranslation.accepted
  same := ZeroTranslation.same
  lowered := by replayLowering zeroNormal

end F0029.RustSearch.ReadBack.Tests
