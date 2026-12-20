import FamilyPreparedGuards

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1350000
set_option Elab.async false

open TypedTLA

def commitVar := key commitTM.ref ++ ".rm"
def commitEnv := SelfEnv.extend commitVar .atom
def commitInner (s : Check.St) := ((commitTM.cx s).quantVar "rm").bind "rm"
theorem commitSelf : commitEnv "self" = some recordShape := by kernel_rfl
theorem commitArg : commitEnv commitVar = some .atom := by kernel_rfl

def allVotes (n : Nat) := Tm.forallIn commitVar (actorSet n)
  (Tm.mem (variableAt commitArg) (ballots commitSelf))

/-- The control export removes the second conjunct. The proof below checks
the complete expression in either case, including the binder and its use. -/
def waitsForVotes : Bool := match commitTM.guard with
  | .mk (.binary .and ..) _ => true
  | _ => false

def commitTest (n : Nat) := if waitsForVotes then Tm.and idle (allVotes n) else idle

theorem commitGuard {s n} (r : Ready (commitTM.cx s) (labels n)) :
    Family.Decl.Term (commitTM.cx s) 992 commitTM.guard (commitTest n) := by
  first
  | have wait : waitsForVotes = true := by kernel_rfl
    simp only [commitTest,wait,↓reduceIte]
    refine and_term r ?_ ?_ ?_
    · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
    · recordExpr r selfBound
    refine all_term r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
    have row : Ready (commitInner s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
    recordExpr row commitSelf
  | have early : waitsForVotes = false := by kernel_rfl
    simp only [commitTest,early,Bool.false_eq_true,↓reduceIte]
    recordExpr r selfBound

#print axioms commitGuard
run_cmd audit ``commitGuard
end F0029.Induction.Run
