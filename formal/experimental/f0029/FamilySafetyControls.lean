import FamilyElabSafe
import FamilyPredicateCases
import FamilyMutants

namespace F0029.Induction.Run
open Pipeline TypedTLA Sample

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Alter the returned model, keeping the production evaluation mode.
Even a successful initial candidate cannot mask a fault in another arm. -/
def emptyStart := {publishModel 2 with init := .any []}
def faultyStart := {publishModel 2 with
  init := .any [(initialAction 2).a,.ret (.var "missing")]}

theorem emptyUnsafe : ¬ Safe emptyStart := by
  intro h
  obtain ⟨v,hv⟩ := h.1.2.2
  exact List.not_mem_nil (a := v) hv

theorem faultyUnsafe :
    faultyStart.evA (fun _ => none) faultyStart.init = ([start],true) ∧ ¬ Safe faultyStart := by
  have bad : faultyStart.evA (fun _ => none) faultyStart.init = ([start],true) := by kernel_rfl
  refine ⟨bad,fun safe => ?_⟩
  have clear := safe.1.2.1
  rw [bad] at clear
  contradiction

theorem initMember : start ∈ (evalActionM Surface.elabCfg (fun _ => none) (initialAction 2).a).1 := by
  rw [initialOutcomes]
  exact .head _

theorem redirectedUnsafe : ¬ Safe {publishModel 2 with next := redirected.a} := by
  let m := {publishModel 2 with next := redirected.a}
  intro safe
  have edge : m.Next start wrong := by
    change wrong ∈ (successors redirected start).1
    rw [redirectCase.2.1]
    exact .head _
  have reachable : Reachable m.Init m.Next wrong := .step (.init initMember) (.inl edge)
  have holds := (safe.2 wrong reachable).2.1 (goalTm 2).e (.head _)
  change observeTwo wrong = .ok (.bool true) at holds
  rw [show observeTwo wrong = .ok (.bool false) by kernel_rfl] at holds
  contradiction

theorem stalledUnsafe : ¬ Safe {publishModel 2 with next := stalled.a} := by
  let m := {publishModel 2 with next := stalled.a}
  intro safe
  have a : m.Next start first := by
    change first ∈ (successors stalled start).1
    rw [show successors stalled start = ([first,second],false) by kernel_rfl]
    exact .head _
  have b : m.Next first complete := by
    change complete ∈ (successors stalled first).1
    rw [show successors stalled first = ([complete],false) by kernel_rfl]
    exact .head _
  have reachable : Reachable m.Init m.Next complete :=
    .step (.step (.init initMember) (.inl a)) (.inl b)
  have progress := (safe.2 complete reachable).2.2 rfl
  exact progress (congrArg Prod.fst stalledCase.1)

#print axioms emptyUnsafe
run_cmd audit ``emptyUnsafe
#print axioms faultyUnsafe
run_cmd audit ``faultyUnsafe
#print axioms redirectedUnsafe
run_cmd audit ``redirectedUnsafe
#print axioms stalledUnsafe
run_cmd audit ``stalledUnsafe
end F0029.Induction.Run
