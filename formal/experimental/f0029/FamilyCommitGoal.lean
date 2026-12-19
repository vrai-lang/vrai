import FamilyCommitStep
import FamilyAllBinders

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def goalParts :=
  (match goalHeader.2.body with
    | .mk [] (.mk (.quant .all [.mk (.mk (.path ⟨[x],_⟩) _) _ _,
        .mk (.mk (.path ⟨[y],_⟩) _) _ _] (.mk [] e _)) _) _ =>
      some (x,y,e)
    | _ => none).get (by kernel_rfl)

def leftVar := goalHeader.2.name.text ++ "." ++ goalParts.1.text
def rightVar := goalHeader.2.name.text ++ "." ++ goalParts.2.1.text
def firstCx (s : Check.St) :=
  ((goalCx s).quantVar goalParts.1.text).bind goalParts.1.text
def secondCx (s : Check.St) :=
  ((firstCx s).quantVar goalParts.2.1.text).bind goalParts.2.1.text

def goalEnv := ((Pipeline.Model.selfTy stateShape).extend leftVar .atom).extend rightVar .atom
theorem goalSelf : goalEnv "self" = some mapShape := by kernel_rfl
theorem goalLeft : goalEnv leftVar = some .atom := by kernel_rfl
theorem goalRight : goalEnv rightVar = some .atom := by kernel_rfl

def consistentTm := Tm.not (Tm.and
  (Tm.eq (readAt goalSelf goalLeft) aborted) (Tm.eq (readAt goalSelf goalRight) committed))
def goalTm (n : Nat) := Tm.forallIn leftVar (actorSet n)
  (Tm.forallIn rightVar (actorSet n) consistentTm)

variable {s : Check.St} {xs : List Ident} {n : Nat}

theorem pairTest (r : Ready (secondCx s) xs) :
    Family.Decl.Term (secondCx s) 992 goalParts.2.2 consistentTm := by
  unfold consistentTm readAt
  refine not_term r ?_
  refine and_term r ?_ ?_ ?_
  · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
  · refine equal_term r ?_ rfl ?_ ?_
    · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
    · refine index_term r ?_ ?_
      · exact getMap r (by kernel_rfl) (by kernel_rfl) rfl goalSelf
      · exact local_term r (by kernel_rfl) (by kernel_rfl) goalLeft
    · exact four_tag (i := 3) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
  · refine equal_term r ?_ rfl ?_ ?_
    · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
    · refine index_term r ?_ ?_
      · exact getMap r (by kernel_rfl) (by kernel_rfl) rfl goalSelf
      · exact local_term r (by kernel_rfl) (by kernel_rfl) goalRight
    · exact four_tag (i := 2) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl

theorem atGoal (r : Ready (goalCx s) (labels n)) :
    statePred s stateShape goalRef.expr = .ok (goalTm n) := by
  have hit := findGoal (s := s) r.tables r.book
  rw [pred_enter goalHeader.2 hit r.tables.effects (by kernel_rfl) (by kernel_rfl) rfl]
  refine bool_block ?_
  unfold goalTm
  refine all_entry r ?_
  refine all_cons r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  have r' : Ready (firstCx s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
  refine all_cons r' (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  exact all_done (pairTest (s := s) (xs := labels n) ⟨rfl,r.plain,r.book,r.tables⟩)

#print axioms pairTest
run_cmd audit ``pairTest
#print axioms atGoal
run_cmd audit ``atGoal
end F0029.Induction.Run
