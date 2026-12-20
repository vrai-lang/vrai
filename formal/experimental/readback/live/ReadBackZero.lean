import ReadBackLink

namespace F0029.RustSearch.ReadBack.Live
open Pipeline
open scoped Views
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def lastRow := view.pairs[1]'(by decide +kernel)
def occurrence := binding.invariants.head?.get (by decide +kernel)

theorem violation : Broken view binding rows occurrence images := by
  have before : view.AtRow view.a.first view.a.initial true :=
    view.check_iff.mp (by decide +kernel)
  have after : view.AtRow lastRow.1 lastRow.2 false :=
    view.check_iff.mp (by decide +kernel)
  have ir : Replay view.a.ir 0 rows ∧ ¬ Lowering.IRSafe view.a.ir :=
    replay_ok (by decide +kernel)
  exact ⟨zeroInput.model, zeroInput.handler, by decide +kernel,
    ⟨lastRow, by decide +kernel, by decide +kernel, before,
      view.firstYield (z := view.start) before (by decide +kernel), after⟩,
    by decide +kernel, view.a.mapped, view.a.aligned,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by decide +kernel,
    ir.1, ir.2, Witness.replayNamedInvC_sound (by decide +kernel),
    Finite.certify _ _ view.e.ready (by decide +kernel), by decide +kernel⟩

def receipt : _root_.Scope.Receipt SourceSem.Val :=
  ⟨binding, .failure (.predicateFalse 0) (.invariant occurrence) images⟩

theorem keyed :
    KeyedReceipt zero zeroWire.2 (.invariant "State::read_back" 0 0 rows.length) receipt := by
  refine ⟨view, ⟨linked⟩, ?_⟩
  have exactRows : zero.answer = .invariant "State::read_back" rows := by kernel_rfl
  rw [exactRows]
  exact .violation violation

end F0029.RustSearch.ReadBack.Live
