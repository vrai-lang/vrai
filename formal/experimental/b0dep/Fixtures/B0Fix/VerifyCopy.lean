import Pipeline.Surface.Meaning

/-! A renamed verbatim copy of `Pipeline.Surface.OfElab` (Verify.lean:40-41)
that imports no legacy module. Only a fingerprint of `Pipeline.Surface.Verify`
recognises it. -/
namespace B0Fix.VerifyCopy
open Pipeline Pipeline.Surface

def Elaborates (fe : Frontend) (name : String) (P : Model → Prop) : Prop :=
  ∃ r, fe.meaning name = .ok r ∧ P r.model

theorem copied (fe : Frontend) (name : String) (P : Model → Prop)
    (h : ∃ r, fe.meaning name = .ok r ∧ P r.model) : Elaborates fe name P := h

end B0Fix.VerifyCopy
