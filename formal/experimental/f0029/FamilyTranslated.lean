import FamilyTail

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

theorem choiceAt (n : Nat) (s t : Check.St)
    (tables : TranslationState s t) (plain : Ordinary s)
    (atoms : t.types[carrierId]? = some ⟨header.carrier.text,.atoms ((labels n).map Ident.text)⟩)
    (book : entriesAt s = annotations (labels n)) :
    let cx := stepCx s
    let Γ := Pipeline.Model.selfTy stateShape
    stepActOf s stateShape route.next Γ true = (do
      return Ta.oneOf (cx.name actor.x.text) (actorSet n) (← armTail stateShape Γ cx actor)) := by
  have bound := (ordinary_reads (cx := stepCx s) plain book actor.p).2.2.1.trans (actorBound _)
  rw [← tables.types] at atoms
  exact arm_step stateShape (Pipeline.Model.selfTy stateShape) actor nextHeader.2
    (key header.next) (by kernel_rfl) (by kernel_rfl) atoms plain.bases bound n (by simp [labels])

theorem translateChoice (n : Nat) (last : Log)
    (book : entriesAt (resultAt (labels n) last) = annotations (labels n)) :
    let s := resultAt (labels n) last
    let cx := stepCx s
    let Γ := Pipeline.Model.selfTy stateShape
    stepActOf s stateShape route.next Γ true = (do
      return Ta.oneOf (cx.name actor.x.text) (actorSet n) (← armTail stateShape Γ cx actor)) := by
  exact choiceAt n _ _ (tablesFor _ last) (ordinaryAt _ _) (declared_atoms _) book

#print axioms translateChoice
run_cmd audit ``translateChoice

theorem stepTranslated (n : Nat) (s : Check.St)
    (tables : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    stepActOf s stateShape route.next (Pipeline.Model.selfTy stateShape) true =
      .ok (translatedAction n) := by
  have eq := choiceAt n s _ tables plain (declared_atoms _) book
  dsimp only at eq
  rw [eq,tailTranslated tables plain book]
  rfl

/-- Both the checker and production translator succeed on the same exported input.
No assumed acceptance, translation result or invariant on the current state. -/
theorem translated (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      stepActOf (resultAt (labels n) last) stateShape route.next (Pipeline.Model.selfTy stateShape) true =
        .ok (translatedAction n) := by
  obtain ⟨last,run,book⟩ := annotated n pos
  exact ⟨last,run,stepTranslated n _ (tablesFor _ last) (ordinaryAt _ _) book⟩

#print axioms translated
run_cmd audit ``translated
end F0029.Induction.Run
