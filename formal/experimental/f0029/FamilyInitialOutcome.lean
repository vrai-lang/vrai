import RecordRules
import FamilyInitialTr
import FamilyOutcomes

namespace F0029.Induction.Run
open Machine Family.Decl Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

open Pipeline.Surface.Tr in
theorem startTranslated (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      stepActOf (resultAt (labels n) last) stateShape route.init (fun _ => none) false =
        .ok (initialAction n) := by
  obtain ⟨last,run,book⟩ := annotated n pos
  exact ⟨last,run,initialTranslation ⟨rfl,ordinaryAt _ _,book,tablesFor _ _⟩⟩

#print axioms startTranslated
run_cmd audit ``startTranslated

def starting (n : Nat) :=
  Val.pair (.map (Parametric.initialMap n (.inl (.bool false)))) columnValue

theorem initialShape (n : Nat) :
    (initialAction n).a = .ret (.pair
      (.mapOf startVar (Machine.atoms (List.range n)) (.inl (.boolLit false))) initialColumn.e) := by
  have dom := actor_elements (Φ := .empty) (Γ := fun _ => none) (List.range n)
  rw [← dom]
  rfl

theorem initialOutcomes (n : Nat) :
    evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a = ([starting n],false) := by
  rw [initialShape]
  refine Eq.trans ?_ (Parametric.Record.initialRecord_eq n (.inl (.bool false)) columnValue)
  change evalActionM machineCfg _ _ = _
  simp only [evalActionM,evalM,atoms_eval,rows_eq]
  rfl

theorem initialAgreement (n : Nat) (pos : 0 < n) :
    evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
      (instanceAtSize n pos).source.initial := by
  rw [initialOutcomes]
  refine (Parametric.Record.initialRecord_eq n (.inl (.bool false)) columnValue).symm.trans ?_
  unfold Source.initial
  rw [instanceSize]
  kernel_rfl

theorem initialReady (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      Surface.Tr.stepActOf (resultAt (labels n) last) stateShape route.init (fun _ => none) false =
        .ok (initialAction n) ∧
      evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
        (instanceAtSize n pos).source.initial ∧
      (instanceAtSize n pos).source.initial = ([starting n],false) := by
  obtain ⟨last,run,start⟩ := startTranslated n pos
  exact ⟨last,run,start,initialAgreement n pos,(initialAgreement n pos).symm.trans (initialOutcomes n)⟩

#print axioms initialOutcomes
run_cmd audit ``initialOutcomes
#print axioms initialReady
run_cmd audit ``initialReady
end F0029.Induction.Run
