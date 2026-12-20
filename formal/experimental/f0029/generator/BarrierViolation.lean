import FiniteVerify
import BarrierRows

/- Compare the search result with the disclosed counterexample only
   after the independent kernel check. Replay uses newest-first order. -/
namespace F0029.Finite.Run.Barrier
open F0029.Barrier
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

def reason := Failure.invariant 0 0 "State" "property"
def path := [early,arrived,started,F0029.Barrier.ready,first,start]

theorem reached :
    claim = .failure reason path ∧ checked.Violation path 0 ∧
    checked.source.observations early = [.ok (.bool false),.ok (.bool true)] := by
  have found : claim = .failure reason path := rfl
  have validated := verified.2.result
  rw [found] at validated
  obtain ⟨_,_,_,_,⟨_,_,violation⟩,_,_⟩ := validated
  exact ⟨found,violation,by decide +kernel⟩

-- Replacing the arrival with a stutter preserves the length but invents
-- a direct jump to release. The strengthening also cannot replace the
-- actual failed occurrence.
theorem rejectsShortcut :
    accepts checked (.failure reason [early,started,started,F0029.Barrier.ready,first,start]) = false := by
  decide +kernel

theorem rejectsRedirect :
    accepts checked (.failure (.invariant 1 1 "State" "strengthening") path) = false := by
  decide +kernel

#print axioms reached
#print axioms rejectsShortcut
#print axioms rejectsRedirect
run_cmd Induction.audit ``reached
run_cmd Induction.audit ``rejectsShortcut
run_cmd Induction.audit ``rejectsRedirect
end F0029.Finite.Run.Barrier
