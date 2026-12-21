import B1V1Kernel
import B1V1Recheck
import B1OrdinaryTactic

/- Second read of each private matrix fixture. No verdict or first-read
   data is an input to the ordinary checker proof. -/
namespace B1.V1.Scheduled.Run
open scoped B1.OrdinaryProof

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 150

def die := matrixRead% "die_hard"
def meter := matrixRead% "front"
def rotor := matrixRead% "orbit"

theorem diePlain : Ordinary die.packet.graph die.packet.call := by b1_ordinary
theorem meterPlain : Ordinary meter.packet.graph meter.packet.call := by b1_ordinary
theorem rotorPlain : Ordinary rotor.packet.graph rotor.packet.call := by b1_ordinary

-- The fixture's first requested identity stands in for a parent pin.
-- The right side is quoted independently, including all envelope fields.
theorem verified :
    Verified Sample.jugInput.packet.id Sample.jugInput die ∧
    Verified Sample.meterInput.packet.id Sample.meterInput meter ∧
    Verified Sample.rotor.packet.id Sample.rotor rotor := by
  exact ⟨Kernel.establish Sample.reclassified.2.2 (by kernel_rfl) diePlain,
    Kernel.establish Sample.reclassified.2.1 (by kernel_rfl) meterPlain,
    Kernel.establish Sample.reclassified.1 (by kernel_rfl) rotorPlain⟩

theorem reports :
    die.result = .invariant ⟨"State::not_solved",0,1,7⟩ ∧
    meter.result = .invariant ⟨"Meter::limit",1,1,3⟩ ∧ rotor.result = .closure 3 := by
  rw [verified.1.same,verified.2.1.same,verified.2.2.same]
  exact ⟨Sample.reports.2.2,Sample.reports.2.1,Sample.reports.1⟩

-- Project safety on the very graphs checked by the second reads.
theorem outcomes :
    ¬ SourceSem.Safe die.packet.graph die.packet.call.model ∧
    ¬ SourceSem.Safe meter.packet.graph meter.packet.call.model ∧
    SourceSem.Safe rotor.packet.graph rotor.packet.call.model := by
  have d := verified.1.verdict
  have m := verified.2.1.verdict
  have r := verified.2.2.verdict
  rw [reports.1] at d
  rw [reports.2.1] at m
  rw [reports.2.2] at r
  exact ⟨d.1,m.1,r.1⟩

#print axioms outcomes
#print axioms verified
#print axioms reports
end B1.V1.Scheduled.Run
