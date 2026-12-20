import FamilyPreparedQuant

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def decisionCx (s : Check.St) := nextCx s (key decisionRef) decisionFn.name.text
def hasCommit := Tm.mem commitMsg (messages selfBound)
def hasAbort := Tm.mem abortMsg (messages selfBound)
def decisionTm := Tm.or (Tm.or
  (Tm.and (Tm.and idle (Tm.not hasCommit)) (Tm.not hasAbort))
  (Tm.and (Tm.and (Tm.eq (phase selfBound) (done true)) hasCommit) (Tm.not hasAbort)))
  (Tm.and (Tm.and (Tm.eq (phase selfBound) (done false)) hasAbort) (Tm.not hasCommit))

theorem decisionTranslated {s xs} (r : Ready (decisionCx s) xs) :
    statePred s stateShape decisionRef.expr = .ok decisionTm := by
  have hit := (preparedReferences (s := s) r.tables r.book).2.2.1
  rw [pred_enter decisionFn hit r.tables.effects (by kernel_rfl) (by kernel_rfl) rfl]
  refine bool_block ?_
  recordExpr r selfBound

#print axioms decisionTranslated
run_cmd audit ``decisionTranslated
end F0029.Induction.Run
