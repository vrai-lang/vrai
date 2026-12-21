import FeasRows
namespace B1Feas.Rows
open Pipeline Pipeline.Lowering F0029.RustSearch

-- Downstream consumer only. No upstream import or packet change.
def original : Profile := ⟨checkLowering,checkLowering_sound⟩

theorem fromInputs {p : Packet} {m} (a : Inputs p m)
    (ok : CertifiedRun.continuationFree p.program = true) :
    Compared original a.ir m := by
  refine ⟨?_,a.lowered⟩
  rw [loadedProgram a.loaded]
  exact ok

end B1Feas.Rows
