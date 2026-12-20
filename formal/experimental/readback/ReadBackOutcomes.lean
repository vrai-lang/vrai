import ReadBackReading
import ReadBackReplay
import ReadBackTransfer

/- Proof instances for the retained packets. No issuer imports this file. -/
namespace F0029.RustSearch.ReadBack.Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000
set_option pp.maxSteps 36

def tailLink : Linked good tailWire.2 TailTranslation.src.1 :=
  ⟨tailInput.checked, tailProduced, tailTranslated, by decide +kernel,
   _, TailTranslation.exactState, TailTranslation.inventory, rfl, tailProjection⟩

def zeroLink : Linked bad zeroWire.2 ZeroTranslation.src.1 :=
  ⟨zeroInput.checked, zeroProduced, zeroTranslated, by decide +kernel,
   _, ZeroTranslation.exactState, ZeroTranslation.inventory, rfl, zeroProjection⟩

theorem tailSubstitution : Substitution good where
  selection := tailInput.model
  handler := tailInput.handler
  closed := SourceSem.EffectLink.boxClosed_true
  correspondence := by
    rw [tailInput.exactGraph, tailInput.model]
    exact SourceSem.EffectLink.tailCorresponds_true
  rows := fun _ h => matched h

theorem tailClosed : Closure good cover sourceCover := by
  obtain ⟨_, ne, nd, cnt, _, mapped, aligned, perm⟩ := capturedCover
  obtain ⟨ok, reached, ir, safe⟩ := directClosure
  exact ⟨ne, nd, cnt, mapped, aligned, completeTail, tailSubstitution, ok, reached, ir, safe,
    ⟨tree, perm, projectedClosure⟩, checkedSource⟩

theorem zeroBroken :
    Broken bad ZeroTranslation.src.1 zeroIRRows zeroOcc zeroSourceRows := by
  obtain ⟨_, xs, n, mapped, aligned, ss, _, yielded⟩ := capturedTrace
  obtain ⟨req, index, reads, slot⟩ := zeroRequest
  exact ⟨zeroInput.model, zeroInput.handler, beginnings.2,
    ⟨lastZero, xs, ss, zeroTrace.1, yielded, zeroTrace.2.2.2.2⟩, n, mapped, aligned,
    by rw [req]; rfl, index, rfl, reads, slot, zeroReplayIR.1, zeroReplayIR.2,
    zeroReplayProduction, zeroReplayProjected, checkedReport⟩

def tailReceipt : _root_.Scope.Receipt SourceSem.Val :=
  ⟨TailTranslation.src.1, .closure sourceCover⟩

def zeroReceipt : _root_.Scope.Receipt SourceSem.Val :=
  ⟨ZeroTranslation.src.1, .failure (.predicateFalse 0) (.invariant zeroOcc) zeroSourceRows⟩

theorem tailKeyed : KeyedReceipt tailWire.1 tailWire.2 (.closure 13) tailReceipt := by
  rw [declarations.1]
  refine ⟨good, ⟨tailLink⟩, ?_⟩
  have len : cover.length = 13 := capturedCover.2.2.2.1.trans capturedCover.2.2.2.2.1
  rw [capturedCover.1, ← len]
  exact .closure tailClosed

theorem zeroKeyed :
    KeyedReceipt zeroWire.1 zeroWire.2 (.invariant "State::read_back" 0 0 2) zeroReceipt := by
  rw [declarations.2.1]
  refine ⟨bad, ⟨zeroLink⟩, ?_⟩
  have len : zeroIRRows.length = 2 := by rw [capturedTrace.2.1]; rfl
  rw [capturedTrace.1, ← len]
  exact .violation zeroBroken

theorem tailVerified : Verified tailWire.1 (some tailWire.2) (.closure 13) :=
  ⟨tailReceipt, tailKeyed⟩

theorem zeroVerified :
    Verified zeroWire.1 (some zeroWire.2) (.invariant "State::read_back" 0 0 2) :=
  ⟨zeroReceipt, zeroKeyed⟩

end F0029.RustSearch.ReadBack.Tests
