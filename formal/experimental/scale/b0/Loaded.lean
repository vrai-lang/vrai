import Attach
import SourcePacket

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

noncomputable def admission := (admitEngine packet).toOption.get (by decide +kernel)
noncomputable def produced := (checkedSome "B0 production"
  (Machine.produce packet.graph packet.id.model)).toOption.get (by decide +kernel)
noncomputable def inputs : Inputs packet produced.val.model :=
  (loadInputs packet produced.val.model (by decide +kernel)
    admission.val admission.property).toOption.get (by decide +kernel)
noncomputable def reading := (selectReading packet).get (by decide +kernel)

theorem agreement :
    SourceSem.Outcome.agrees packet.graph packet.id.model inputs.binding = true := by decide +kernel
theorem loaded : CertifiedRun.cover inputs.ir d.rows = .ok () := joined.loaded inputs
theorem inventory : B0.V1.aligned packet reading.val = true := by decide +kernel
theorem layout :
    B0.V1.Layout packet.graph.entry reading.val (B0.V1.sites packet) inputs.binding := by decide +kernel

#print axioms agreement
#print axioms loaded
#print axioms inventory
#print axioms layout
end F0029.Indexed.Sample
