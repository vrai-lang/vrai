import FamilyChecks
import FamilyRequestList

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def goalTerms (n : Nat) := [goalTm n]

theorem translateGoals {n : Nat} {s : Check.St}
    (t : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    RequestList s stateShape header.invs (goalTerms n) := by
  rw [show header.invs = [goalRef] by kernel_rfl]
  exact RequestList.cons (findGoal t book) (by kernel_rfl)
    (atGoal (s := s) (n := n) ⟨rfl,plain,book,t⟩) RequestList.nil

#print axioms translateGoals
run_cmd audit ``translateGoals
end F0029.Induction.Run
