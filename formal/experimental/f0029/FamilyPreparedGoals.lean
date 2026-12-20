import FamilyChecks

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 700000
set_option Elab.async false

def goalTerms (n : Nat) := [goalTm n,preparedTm n,decisionTm,votesTm n]

theorem translateGoals {n : Nat} {s : Check.St}
    (t : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    RequestList s stateShape header.invs (goalTerms n) := by
  rw [preparedRequests.1]
  obtain ⟨a,b,c,d⟩ := preparedReferences t book
  refine RequestList.cons a (by kernel_rfl) (atGoal (n := n) ⟨rfl,plain,book,t⟩) ?_
  refine RequestList.cons b (by kernel_rfl) (preparedTranslated (n := n) ⟨rfl,plain,book,t⟩) ?_
  refine RequestList.cons c (by kernel_rfl) (decisionTranslated (xs := labels n) ⟨rfl,plain,book,t⟩) ?_
  exact RequestList.cons d (by kernel_rfl) (votesTranslated (n := n) ⟨rfl,plain,book,t⟩)
    RequestList.nil

#print axioms translateGoals
run_cmd audit ``translateGoals
end F0029.Induction.Run
