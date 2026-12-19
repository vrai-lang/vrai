import FamilyCommitGuards

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def commitAction (n : Nat) :=
  Ta.req (commitTest n) (Ta.ret ((saving decideSelf decideParam committed).cast mapState))
def abortAction (n : Nat) :=
  Ta.req (abortTest n) (Ta.ret ((saving decideSelf decideParam aborted).cast mapState))

def translatedTail (n : Nat) : Ta .empty actorEnv stateShape :=
  Ta.any [Ta.letAct prepVar (variableAt boundActor) prepAction,
    Ta.letAct decideVar (variableAt boundActor) (Ta.any [commitAction n,abortAction n])]

def translatedAction (n : Nat) : Ta .empty (Pipeline.Model.selfTy stateShape) stateShape :=
  Ta.oneOf actorVar (actorSet n) (translatedTail n)

theorem tailTranslated {s n} (tables : TranslationState s (declared (labels n)))
    (plain : Ordinary s) (book : entriesAt s = annotations (labels n)) :
    armTail stateShape (Pipeline.Model.selfTy stateShape) (stepCx s) actor = .ok (translatedTail n) := by
  have r : Ready (decideCx s) (labels n) := ⟨rfl,plain,book,tables⟩
  refine dispatch (s := s) (xs := labels n) ⟨rfl,plain,book,tables⟩ ?_ ?_ ?_
  · exact prepareTranslated (xs := labels n) ⟨rfl,plain,book,tables⟩
  · exact guarded_return (d := 982) mapState (commitGuard r) (commitValue r)
  · exact guarded_return (d := 982) mapState (abortGuard r) (abortValue r)

end F0029.Induction.Run
