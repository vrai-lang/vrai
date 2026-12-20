import FamilyElabSafe

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

theorem boundedPublishElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" := by
  rw [show "workers" = request.2 by kernel_rfl]
  exact familyElabSafe n pos

theorem stampSlots (n : Nat) (pos : 0 < n) :
    request.2 = "workers" ∧ header.labels.length = 2 ∧
    header.invs.map key = ["State::recorded"] ∧
    (instanceAtSize n pos).source.index 0 = 1 ∧
    Tr.accept (graphAt n) "workers" = .ok (familyFull n) ∧
    (familyFull n).invNames = ["(declared types)", "recorded"] ∧
    (familyFull n).model.M.invs = [stampTest.e,(goalTm n).e] ∧
    (familyFull n).inductiveInv = some [stampTest] ∧
    (familyFull n).model.M.deadlock = true := by
  have sel : request.2 = "workers" := by kernel_rfl
  exact ⟨sel,by kernel_rfl,by kernel_rfl,by kernel_rfl,sel ▸ acceptedFull n pos,
    by kernel_rfl,rfl,rfl,by kernel_rfl⟩

theorem stampAnchor :
    Tr.accept raw.1 "workers" = .ok (familyFull 2) ∧
    ElabSafe (Tr.Frontend.tr raw.1) "workers" := by
  have name : raw.2 = "workers" := by kernel_rfl
  rw [← name]
  refine ⟨?_,rawElabSafe⟩
  rw [← originalExport.1,← (stampSlots 2 (by decide)).2.1]
  exact acceptedAnchor

#print axioms boundedPublishElabSafe
run_cmd audit ``boundedPublishElabSafe
#print axioms stampSlots
run_cmd audit ``stampSlots
#print axioms stampAnchor
run_cmd audit ``stampAnchor
end F0029.Induction.Run
