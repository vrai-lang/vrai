import FamilyPreparedWait
import FamilyFieldSteps
import FamilyReturnTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
set_option Elab.async false

open TypedTLA
variable {s : Check.St} {xs : List Ident}

theorem columnNames : firstSlot.name = "rm_state" ∧ tmSlot.name = "tm_state" ∧
    votesSlot.name = "tm_prepared" ∧ messagesSlot.name = "msgs" :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

/-- Only the destination layout depends on this record. Field lookup decides
which columns are inherited, and expression translation handles each RHS. -/
macro "recordWrites " r:ident v:ident : tactic => `(tactic| (
  refine record_update $r (by kernel_rfl) ((layoutAt _).trans (congrArg some recordState.symm))
    (declFields _) (layoutFields $r) rfl $v rfl ?_ (packValues _ _ _ _)
  rw [destinations]
  unfold valuesOf
  fieldValues $r
  all_goals simp only [written,List.find?,columnNames,String.reduceBEq,
    Option.bind,Option.get_some]
  all_goals recordExpr $r $v))

def postMessage {Γ} (v : Γ "self" = some recordShape) (m : Tm .empty Γ msgShape) :=
  Tm.setUnion (messages v) (setLit msgShape [m])

def decide (b : Bool) (m : Tm .empty SelfEnv msgShape) :=
  pack (rmMap selfBound) (done b) (ballots selfBound) (postMessage selfBound m)

def yesAction (n : Nat) := Ta.req (commitTest n) (Ta.ret ((decide true commitMsg).cast recordState))
def noAction := Ta.req idle (Ta.ret ((decide false abortMsg).cast recordState))

theorem yesTranslated {n} (r : Ready (commitTM.cx s) (labels n)) :
    BlockAct (commitTM.cx s) 994 commitTM.body (yesAction n) := by
  refine guarded_return (d := 991) recordState ((commitGuard r).expect rfl) ?_
  recordWrites r selfBound

theorem noTranslated (r : Ready (abortTM.cx s) xs) :
    BlockAct (abortTM.cx s) 994 abortTM.body noAction := by
  refine guarded_return (d := 991) recordState ((abortGuard r).expect rfl) ?_
  recordWrites r selfBound

#print axioms yesTranslated
run_cmd audit ``yesTranslated
#print axioms noTranslated
run_cmd audit ``noTranslated
end F0029.Induction.Run
