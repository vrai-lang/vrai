import FamilyRecordedBody
import FamilyPredicateEntry

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

theorem atGoal {s : Check.St} {n : Nat}
    (r : Recorded (goalCx s) (declared (labels n)) (annotations (labels n))) :
    statePred s stateShape goalRef.expr = .ok (goalTm n) := by
  have hit := findGoal (s := s) r.tables r.book
  rw [pred_enter goalHeader.2 hit r.tables.effects (by kernel_rfl) (by kernel_rfl) rfl]
  refine bool_block ?_
  unfold goalTm
  refine all_term r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  exact innerTranslation (s := s) (xs := labels n) ⟨rfl,r.plain,r.book,r.tables⟩

theorem recordedTranslation (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      header.invs.mapM (fun p => statePred (resultAt (labels n) last) stateShape p.expr) =
        .ok [goalTm n] := by
  obtain ⟨last,run,book⟩ := annotated n pos
  refine ⟨last,run,?_⟩
  have hit := atGoal (s := resultAt (labels n) last) (n := n) ⟨rfl,ordinaryAt _ _,book,tablesFor _ _⟩
  rw [show header.invs = [goalRef] by kernel_rfl,List.mapM_cons,hit]
  rfl

#print axioms recordedTranslation
run_cmd audit ``recordedTranslation
end F0029.Induction.Run
