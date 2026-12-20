import FamilyPreparedPair

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def preparedCx (s : Check.St) := nextCx s (key preparedRef) preparedFn.name.text
def preparedInner (s : Check.St) := ((preparedCx s).quantVar "rm").bind "rm"
def preparedVar := preparedFn.name.text ++ ".rm"
def preparedEnv := SelfEnv.extend preparedVar .atom
theorem preparedSelf : preparedEnv "self" = some recordShape := by kernel_rfl
theorem preparedArg : preparedEnv preparedVar = some .atom := by kernel_rfl

def preparedRow := Tm.or (Tm.not (Tm.mem commitMsg (messages preparedSelf)))
  (Tm.and (Tm.mem (variableAt preparedArg) (ballots preparedSelf))
    (Tm.mem (vote (variableAt preparedArg)) (messages preparedSelf)))
def preparedTm (n : Nat) := Tm.forallIn preparedVar (actorSet n) preparedRow

theorem preparedTranslated {s n} (r : Ready (preparedCx s) (labels n)) :
    statePred s stateShape preparedRef.expr = .ok (preparedTm n) := by
  have hit := (preparedReferences (s := s) r.tables r.book).2.1
  rw [pred_enter preparedFn hit r.tables.effects (by kernel_rfl) (by kernel_rfl) rfl]
  refine bool_block ?_
  refine all_term r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  have row : Ready (preparedInner s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
  recordExpr row preparedSelf

def votesCx (s : Check.St) := nextCx s (key votesRef) votesFn.name.text
def votesInner (s : Check.St) := ((votesCx s).quantVar "rm").bind "rm"
def votesVar := votesFn.name.text ++ ".rm"
def votesEnv := SelfEnv.extend votesVar .atom
theorem votesSelf : votesEnv "self" = some recordShape := by kernel_rfl
theorem votesArg : votesEnv votesVar = some .atom := by kernel_rfl

def hasVote := Tm.mem (vote (variableAt votesArg)) (messages votesSelf)
def status := Tm.mapIdx (rmMap votesSelf) (variableAt votesArg)
def votesRow := Tm.and (Tm.and
  (Tm.or (Tm.not (Tm.mem (variableAt votesArg) (ballots votesSelf))) hasVote)
  (Tm.or (Tm.or (Tm.or (Tm.not hasVote) (Tm.mem abortMsg (messages votesSelf)))
    (Tm.eq status prepared)) (Tm.eq status committed)))
  (Tm.or (Tm.not (Tm.eq status committed)) (Tm.mem commitMsg (messages votesSelf)))
def votesTm (n : Nat) := Tm.forallIn votesVar (actorSet n) votesRow

theorem votesTranslated {s n} (r : Ready (votesCx s) (labels n)) :
    statePred s stateShape votesRef.expr = .ok (votesTm n) := by
  have hit := (preparedReferences (s := s) r.tables r.book).2.2.2
  rw [pred_enter votesFn hit r.tables.effects (by kernel_rfl) (by kernel_rfl) rfl]
  refine bool_block ?_
  refine all_term r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  have row : Ready (votesInner s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
  recordExpr row votesSelf

#print axioms preparedTranslated
run_cmd audit ``preparedTranslated
#print axioms votesTranslated
run_cmd audit ``votesTranslated
end F0029.Induction.Run
