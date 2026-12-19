import FamilyTail

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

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
