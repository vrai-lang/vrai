import FamilyPreparedManagers

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def translatedAction (n : Nat) : Step :=
  schedule n (yesAction n) noAction receiveAction prepareRMAction chooseRMAction
    commitRMAction abortRMAction

theorem stepTranslated (n : Nat) (s : Check.St)
    (tables : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    stepActOf s stateShape route.next SelfEnv true = .ok (translatedAction n) := by
  refine dispatch (s := s) ⟨rfl,plain,book,tables⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact yesTranslated ⟨rfl,plain,book,tables⟩
  · exact noTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩
  · exact receiveTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩
  · exact prepareRMTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩
  · exact chooseRMTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩
  · exact commitRMTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩
  · exact abortRMTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩

theorem translated (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      stepActOf (resultAt (labels n) last) stateShape route.next SelfEnv true =
        .ok (translatedAction n) := by
  obtain ⟨last,run,book⟩ := annotated n pos
  exact ⟨last,run,stepTranslated n _ (tablesFor _ last) (ordinaryAt _ _) book⟩

#print axioms stepTranslated
run_cmd audit ``stepTranslated
#print axioms translated
run_cmd audit ``translated
end F0029.Induction.Run
