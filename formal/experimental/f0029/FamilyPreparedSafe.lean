import FamilyElabSafe
import FamilySlots

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1050000
set_option Elab.async false

/-- The strengthened prepared.spock export requests four predicates. -/
theorem preparedSlots (n : Nat) (pos : 0 < n) :
    request.2 = "three_rms" ∧ header.labels.length = 3 ∧
    header.carrier.text = "RM" ∧ header.labels.map Ident.text = ["r1","r2","r3"] ∧
    header.invs.map key = ["State::consistent","State::all_prepared","State::decision","State::votes"] ∧
    (∀ i, (instanceAtSize n pos).source.index i = i) ∧
    Tr.accept (graphAt n) "three_rms" = .ok (familyFull n) ∧
    (familyFull n).invNames = ["consistent","all_prepared","decision","votes"] ∧
    (familyFull n).model.M.invs = [(goalTm n).e,(preparedTm n).e,decisionTm.e,(votesTm n).e] ∧
    (familyFull n).inductiveInv = some [] ∧ (familyFull n).model.M.deadlock = true ∧
    waitsForVotes = true := by
  have sel : request.2 = "three_rms" := by kernel_rfl
  exact ⟨sel,by kernel_rfl,by kernel_rfl,by kernel_rfl,preparedRequests.2.1,
    fun i => ((slotAgreement n pos i (.bool false)).2.1).trans (Nat.zero_add i),
    sel ▸ acceptedFull n pos,by kernel_rfl,rfl,rfl,
    by kernel_rfl,by kernel_rfl⟩

theorem preparedElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms" := by
  rw [← (preparedSlots n pos).1]
  exact familyElabSafe n pos

theorem preparedAnchor :
    graphAt 3 = raw.1 ∧ raw.2 = "three_rms" ∧
    Tr.accept raw.1 "three_rms" = .ok (familyFull 3) ∧
    ElabSafe (Tr.Frontend.tr raw.1) "three_rms" := by
  have sel : request.2 = "three_rms" := by kernel_rfl
  have size : header.labels.length = 3 := by kernel_rfl
  rw [← originalExport.1,← sel,← size]
  exact ⟨original,rfl,acceptedAnchor,by rw [originalExport.1]; exact rawElabSafe⟩

theorem preparedDeadlockFree (n : Nat) (pos : 0 < n) :
    let m := familyModel n
    ∀ s, TypedTLA.Reachable m.Init m.Next s →
      (m.evA (Pipeline.Model.env s) m.next).1 ≠ [] := by
  intro m s path
  exact (((productionIff n pos).mpr (sourceSafe n pos)).2 s path).2.2 (by kernel_rfl)

#print axioms preparedSlots
run_cmd audit ``preparedSlots
#print axioms preparedElabSafe
run_cmd audit ``preparedElabSafe
#print axioms preparedAnchor
run_cmd audit ``preparedAnchor
#print axioms preparedDeadlockFree
run_cmd audit ``preparedDeadlockFree
end F0029.Induction.Run
