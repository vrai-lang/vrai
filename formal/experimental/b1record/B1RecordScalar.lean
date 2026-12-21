import B1RecordRun
import ReceiverSum

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {ts : Fin cs.length → Machine.Term}

-- Adapter to this checkout's scalar interface. The assembly rules
-- themselves only depend on the common Scalar conclusion.
theorem fromRead {e} (h : Receiver.ReadAt cs ctx l env t n m flat e) :
    Scalar cs ctx l env t n m flat e := by
  intro s ρ σ v z fields lex size rel room w safe
  obtain ⟨code,read,p⟩ := (h fields lex size rel).2 256 room w safe
  exact ⟨_,read,fun scope Φ => p.proof scope Φ,p.run []⟩

theorem fromDerives (h : ∀ x e, (x,some e) ∈ r.fs → Receiver.Derives e) :
    Children cs ctx l env init t n m flat r := by
  intro _ x e mem
  exact fromRead (h x e mem)

#print axioms fromRead
end B1.V1.Assembly
