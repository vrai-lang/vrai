import FamilyRecordedBody
import FamilyPredicateEntry

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 350000
set_option Elab.async false

theorem onlyRequest : header.invs = [goalRef] := by kernel_rfl

theorem findGoal {s : Check.St} {xs : List Ident}
    (tables : TranslationState s (declared xs))
    (book : entriesAt s = annotations xs) :
    refFn s goalRef.expr = .ok (goalHeader.2,0,key goalRef) := by
  have recd : s.resAt.get? (site goalRef) = some (.fn (key goalRef)) := by
    change (entriesAt s).res (site goalRef) = _
    rw [book]
    kernel_rfl
  have decl : signature schema.names stateId methods goalRef =
      some (.fn [.def_ stateId] .bool) := by kernel_rfl
  have defn : s.fnDefs.get? (key goalRef) = some (goalHeader.2,0) := by
    rw [tables.definitions,((tablesAt xs).hit decl).2]
    kernel_rfl
  unfold site at recd
  simp only [refFn,pathKey,refPath,Frame.Ref.expr,Bind.bind,Except.bind,pure,Except.pure,recd,defn]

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
  rw [onlyRequest,List.mapM_cons,hit]
  rfl

#print axioms recordedTranslation
run_cmd audit ``recordedTranslation
end F0029.Induction.Run
