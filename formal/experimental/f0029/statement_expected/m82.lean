/- Reviewed reference statements (#577), written apart from the endpoints.
Shared by the three M8.2 production families, each in its own build. Names
resolve as in the family's own namespace. -/
namespace F0029.Induction.Run

section
open Pipeline.Surface

def _root_.StatementReference.«F0029.Induction.Run.checkedExport» : Prop :=
  ElabSafe (Tr.Frontend.tr raw.1) raw.2

end

section
open Machine Family.Decl TypedTLA Pipeline

def _root_.StatementReference.«F0029.Induction.Run.slotAgreement» : Prop :=
  ∀ (n : Nat) (pos : 0 < n) (i : Nat) (v : Val),
    let c := instanceAtSize n pos
    let m := (familyFull n).meaning.model
    (Surface.Tr.Frontend.tr (graphAt n)).meaning request.2 = .ok (familyFull n).meaning ∧
    c.source.index i = generatedTm.toList.length + i ∧
    m.invs[c.source.index i]?.isSome = header.invs[i]?.isSome ∧
    m.invs[c.source.index i]?.map (m.ev (Model.env v)) =
      ((header.invs[i]?).bind c.source.plan.lookup).map
        (fun e => e.eval n (Source.bind v)) ∧
    ∀ e, c.source.plan.generated = some e →
      m.invs[0]?.map (m.ev (Model.env v)) = some (e.eval n (Source.bind v))

end

end F0029.Induction.Run
