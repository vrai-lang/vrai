import Attach

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

noncomputable def admission := (admitEngine packet).toOption.get (by decide +kernel)
noncomputable def inputs : Inputs packet Kernel.capture.2.1 :=
  (loadInputs packet Kernel.capture.2.1 (by decide +kernel)
    admission.val admission.property).toOption.get (by decide +kernel)

theorem agreement :
    SourceSem.Outcome.agrees packet.graph packet.id.model inputs.binding = true := by decide +kernel

theorem loaded : CertifiedRun.cover inputs.ir d.rows = .ok () := joined.loaded inputs

#print axioms agreement
#print axioms loaded
end F0029.Indexed.Sample
