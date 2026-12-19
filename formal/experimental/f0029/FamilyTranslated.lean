import FamilyValueTr
import FamilyReturnTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem pairLayout : pairShape = stateShape := by kernel_rfl

def translatedBody : Ta .empty updateEnv stateShape :=
  Ta.req testTm (Ta.ret (updateTm.cast pairLayout))

def translatedTail : Ta .empty actorEnv stateShape :=
  Ta.letAct paramVar (variableAt boundActor) translatedBody

def translatedAction (n : Nat) : Ta .empty (Pipeline.Model.selfTy stateShape) stateShape :=
  Ta.oneOf actorVar (actorSet n) translatedTail

theorem bodyTranslated {s xs} (r : ReadyBody s xs) :
    translateBody s = .ok translatedBody := by
  unfold translateBody Guarded.stmts translatedBody
  exact guarded_return (d := 988) pairLayout (condition r) (valueTerm r)

theorem tailTranslated {s xs} (tables : TranslationState s (declared xs))
    (plain : Ordinary s) (book : entriesAt s = annotations xs) :
    armTail stateShape (Pipeline.Model.selfTy stateShape) (stepCx s) actor = .ok translatedTail := by
  have r : ReadyBody s xs := ⟨rfl,plain,book,tables⟩
  rw [inlineAt tables plain book,bodyTranslated r]
  rfl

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
