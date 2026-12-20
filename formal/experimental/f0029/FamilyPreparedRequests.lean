import FamilyMapField
import FamilyRequestList

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

/-- Read the declarations in occurrence order from the selected model. -/
def goalAt (i : Nat) (h : i < header.invs.length) := header.invs[i]

def preparedRef := goalAt 1 (of_decide_eq_true (by kernel_rfl))
def decisionRef := goalAt 2 (of_decide_eq_true (by kernel_rfl))
def votesRef := goalAt 3 (of_decide_eq_true (by kernel_rfl))

def preparedFn := ((source methods preparedRef).get (by kernel_rfl)).2
def decisionFn := ((source methods decisionRef).get (by kernel_rfl)).2
def votesFn := ((source methods votesRef).get (by kernel_rfl)).2

theorem preparedRequests :
    header.invs = [goalRef,preparedRef,decisionRef,votesRef] ∧
    header.invs.map key = ["State::consistent","State::all_prepared","State::decision","State::votes"] ∧
    header.deadlock = true := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem preparedReferences {s : Check.St} {xs : List Ident}
    (tables : TranslationState s (declared xs)) (book : entriesAt s = annotations xs) :
    refFn s goalRef.expr = .ok (goalHeader.2,0,key goalRef) ∧
    refFn s preparedRef.expr = .ok (preparedFn,0,key preparedRef) ∧
    refFn s decisionRef.expr = .ok (decisionFn,0,key decisionRef) ∧
    refFn s votesRef.expr = .ok (votesFn,0,key votesRef) := by
  refine ⟨findGoal tables book,?_,?_,?_⟩
  all_goals exact resolveRequest tables book (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

#print axioms preparedRequests
run_cmd audit ``preparedRequests
#print axioms preparedReferences
run_cmd audit ``preparedReferences
end F0029.Induction.Run
