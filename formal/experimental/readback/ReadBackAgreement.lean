import ReadBackChecked
import ReadBackSweepTailPlain
import ReadBackSweepTailRecorded
import ReadBackSweepZeroPlain
import ReadBackSweepZeroRecorded

namespace F0029.RustSearch.ReadBack.Tests
open _root_.Surface.Check Pipeline.Surface

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def agreement {p : Packet} (a : Admission p) {s t : St}
    (off : checkModel p.graph p.id.model false = .ok s)
    (on : checkModel p.graph p.id.model true = .ok t)
    (table : t.effects = bindingOf a.layout) : Agreement a where
  plain := s
  unrecorded := off
  recorded := {
    st := t
    produced := by unfold Front.run; rw [on]; rfl
    exactTable := table
  }
  recording := on

def tailAgreement : Agreement tailInput.admitted :=
  agreement _ TailPlain.accepts TailRecorded.accepts tailPlan.table

def zeroAgreement : Agreement zeroInput.admitted :=
  agreement _ ZeroPlain.accepts ZeroRecorded.accepts zeroPlan.table

/-- Distinguish the actual recorded tables even though the two tagged
    initial states have equal erased values. -/
theorem excludeCrossedTables :
    (∀ st, Front.run tail.graph tail.id.model = .ok st →
      st.effects ≠ bindingOf zeroInput.admitted.layout) ∧
    (∀ st, Front.run zero.graph zero.id.model = .ok st →
      st.effects ≠ bindingOf tailInput.admitted.layout) := by
  have diff : bindingOf tailInput.admitted.layout ≠ bindingOf zeroInput.admitted.layout := by
    decide +kernel
  constructor
  · intro st h
    rw [tailAgreement.determines h]
    exact diff
  · intro st h
    rw [zeroAgreement.determines h]
    exact Ne.symm diff

theorem neitherPlain : ¬ Nonempty (Links tail) ∧ ¬ Nonempty (Links zero) :=
  ⟨tailAgreement.recorded.excludes_links, zeroAgreement.recorded.excludes_links⟩

end F0029.RustSearch.ReadBack.Tests
