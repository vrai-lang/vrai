import ReadBackChecked
import ReadBackTranslateTail
import ReadBackTranslateZero

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline Pipeline.Surface Pipeline.Lowering

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The action normalizer needs its recursion equations for kernel replay.
    Compute just these two subterms of F0020, leaving the entire lift,
    including the alias-free alternative and every other comparison, intact. -/
structure Normal (m : Model) where
  init : {a // Alias.eliminate [] m.init = a}
  next : {a // Alias.eliminate stateVars m.next = a}

attribute [local cbv_eval] Alias.renameA.eq_def Alias.eliminate.eq_def Alias.eliminateList.eq_def

macro "proveNormal" : tactic => `(tactic| (
  constructor
  all_goals
    refine ⟨?_, ?_⟩
    rotate_left
    conv => lhs; cbv))

def tailNormal : Normal TailTranslation.candidate := by proveNormal
def zeroNormal : Normal ZeroTranslation.candidate := by proveNormal

macro "replayLowering " n:term : tactic => `(tactic| (
  simp only [checkLowering, modelEq, Alias.aeqRight, ($n).init.property, ($n).next.property]
  decide +kernel))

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
