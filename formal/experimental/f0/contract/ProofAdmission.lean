import ProofInput

namespace ProofSource.Kernel
open Run
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def proposed : Packet := read_packet%

theorem admission : Admitted original target proposed :=
  ⟨rfl, rfl, rfl, rfl⟩

end ProofSource.Kernel
