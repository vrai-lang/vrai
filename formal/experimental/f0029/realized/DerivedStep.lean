import DerivedMoves

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 950000
set_option Elab.async false


open Bridge.Generated

-- The template is typed via the production derivation even at zero. The
-- actual family checker and safety theorem below still require positivity.
theorem readyAt (n : Nat) : ∃ s, Ready (stepCx s) (labels n) := by
  let xs := labels n
  obtain ⟨last,_,tracking,_⟩ := (program xs).recordings (noCalls xs)
    (unused (of_decide_eq_true (by kernel_rfl))) (distinctSites xs)
  exact ⟨resultAt xs last,rfl,ordinaryAt _ _,(lowered_notes (declared xs) last header stateId).trans
    (congrArg ((refs header).foldl refer) (annotationsAt xs last tracking)), tablesFor _ _⟩

theorem nextShape (n : Nat) (s : Check.St) (r : Ready (stepCx s) (labels n)) :
    (derivedStep n s r).val.a = (candidate n).next := by domain_shape

def translatedAction (n : Nat) : Step :=
  ⟨(candidate n).next, by
    obtain ⟨s,r⟩ := readyAt n
    rw [← nextShape n s r]
    exact (derivedStep n s r).val.ok⟩

theorem sameAction {Γ} {a b : Ta .empty Γ stateShape} (h : a.a = b.a) : a = b := by
  cases a; cases b; cases h; rfl

theorem stepTranslated (n : Nat) (s : Check.St)
    (tables : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    stepActOf s stateShape route.next SelfEnv true = .ok (translatedAction n) := by
  have r : Ready (stepCx s) (labels n) := ⟨rfl,plain,book,tables⟩
  exact (derivedStep n s r).property.trans (congrArg Except.ok (sameAction (nextShape n s r)))

theorem orderedStep (n : Nat) (pos : 0 < n) :
    ∃ last, RecordedProgram n last ∧
      stepActOf (resultAt (labels n) last) stateShape route.next SelfEnv true =
        .ok (translatedAction n) := by
  obtain ⟨last,r⟩ := recordedProgram n pos
  exact ⟨last,r,stepTranslated n _ (tablesFor _ _) (ordinaryAt _ _) r.book⟩

#print axioms nextShape
#print axioms stepTranslated
#print axioms orderedStep
run_cmd audit ``nextShape
run_cmd audit ``stepTranslated
run_cmd audit ``orderedStep
end F0029.Induction.Run
