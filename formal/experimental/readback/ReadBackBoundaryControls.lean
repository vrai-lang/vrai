import ReadBackBoundary
import ReadBackRowControls
import ReadBackSourceControls

namespace F0029.RustSearch.ReadBack.Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

theorem admissions :
    Boundary tail (.keyed "Log" "Tail") ∧ Boundary zero (.keyed "Log" "Zero") := by
  unfold Boundary
  decide +kernel

theorem stillPlain :
    dispatch (retained% "one_proc") = some .plain ∧
    dispatch (retained% "two_procs") = some .plain ∧
    dispatch (retained% "three_rms") = some .plain := by decide +kernel

theorem refused :
    dispatch {tail with graph := ambiguous} = none ∧
    dispatch {tail with graph := mutate true} = none ∧
    dispatch {tail with graph := mutate false} = none ∧
    dispatch (redirect tail 6) = none ∧
    dispatch (replaceFirst tail zero) = none ∧ dispatch (later swapKeys) = none := by
  decide +kernel

/-- Executable cross-check only. The production theorem requires Recorded
    and cannot consume this observation as a proof. -/
def agreesWithFront (p : Packet) : Bool :=
  match admit p, Pipeline.Surface.Front.run p.graph p.id.model with
  | some a, .ok st => st.effects == bindingOf a.layout
  | _, _ => false

#guard agreesWithFront tail
#guard agreesWithFront zero

end F0029.RustSearch.ReadBack.Tests
