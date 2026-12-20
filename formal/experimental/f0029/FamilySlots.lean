import FamilyOutcomeTransfer

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

/-- Transport the occurrence contract through the accepted production
model. Optional results distinguish an absent occurrence from a fault. -/
theorem slotAgreement (n : Nat) (pos : 0 < n) (i : Nat) (v : Val) :
    let c := instanceAtSize n pos
    let m := (familyFull n).meaning.model
    (Surface.Tr.Frontend.tr (graphAt n)).meaning request.2 = .ok (familyFull n).meaning ∧
    c.source.index i = generatedTm.toList.length + i ∧
    m.invs[c.source.index i]?.isSome = header.invs[i]?.isSome ∧
    m.invs[c.source.index i]?.map (m.ev (Model.env v)) =
      ((header.invs[i]?).bind c.source.plan.lookup).map
        (fun e => e.eval n (Source.bind v)) ∧
    ∀ e, c.source.plan.generated = some e →
      m.invs[0]?.map (m.ev (Model.env v)) = some (e.eval n (Source.bind v)) := by
  let c := instanceAtSize n pos
  let m := (familyFull n).meaning.model
  have atSlot (j : Nat) :
      m.invs[j]?.map (m.ev (Model.env v)) = c.model.invs[j]?.map (c.model.ev (Model.env v)) := by
    have eq := (familyAgreement n pos).observations v
    have both := congrArg (fun xs => xs[j]?) (eq.trans (c.observations v).symm)
    simpa only [List.getElem?_map] using both
  have inv : c.source.frame.header.invs = header.invs := by kernel_rfl
  have size : c.source.size = n := instanceSize n pos
  obtain ⟨present,read⟩ := c.request i v
  refine ⟨familyMeaning n pos, by kernel_rfl,?_,?_,?_⟩
  · rw [← inv,← present]
    simpa only [Option.isSome_map] using congrArg Option.isSome (atSlot (c.source.index i))
  · rw [atSlot,read,inv,size]
  · intro e he
    rw [atSlot,c.generated he,size]

#print axioms slotAgreement
run_cmd audit ``slotAgreement
end F0029.Induction.Run
