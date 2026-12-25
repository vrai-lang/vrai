import ProofKernel
import ProofCapture

namespace ProofSource.Run
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

#time theorem verified : Certifies original target capture := by
  have same : capture = Kernel.proposed := rfl
  rw [same]
  exact Kernel.established

theorem sourceReading : Admitted original target capture ∧ SourceSem.Safe original target :=
  ⟨verified.admitted, verified.safe⟩

end ProofSource.Run
