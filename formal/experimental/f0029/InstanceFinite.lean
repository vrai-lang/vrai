import InstanceAgreement
import FiniteVerify

namespace F0029.Instance.Run
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

-- The certificate and the production agreement use one Checked index.
theorem finite : Agrees ∧ Finite.Certified checked Finite.Run.claim :=
  ⟨agreement,Finite.Run.verified.2⟩

-- Includes changing an occurrence or slot while retaining the same trace.
theorem rejectRelabel {why tr other}
    (replay : Finite.Run.claim = .failure why tr) (changed : other ≠ why) :
    Finite.accepts checked (.failure other tr) = false := by
  have result := finite.2.result
  rw [replay] at result
  have exactReason := result.2.2.2.1
  simp only [Finite.accepts,exactReason,Option.some.injEq,Ne.symm changed,
    decide_false,Bool.and_false,Bool.false_and]

#print axioms finite
run_cmd Induction.audit ``finite
run_cmd Induction.audit ``rejectRelabel
end F0029.Instance.Run
