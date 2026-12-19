import FamilyChecked
import FamilyLookups

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def route := selectedBehavior header.init header.next initHeader nextHeader

theorem behaviorAt {xs : List Ident} {u v}
    (a : Accepted methods (specialized xs) (initial xs) (declared xs) u v) :
    Tr.behaviorOf {v with effects := []} = .ok route := by
  have r := Family.readFrame {v with effects := []} (frame xs)
    ⟨header.carrier,xs,header.atomSpan⟩ rfl (by kernel_rfl) (by kernel_rfl)
    ((congrArg Check.ResolvedModel.entries a.model).trans (by kernel_rfl))
  have ir := (a.resolution.reference header.init (.head _)).1.1
  have nr := (a.resolution.reference header.next (.tail _ (.head _))).1.1
  have i : (frame xs).init = header.init := by kernel_rfl
  have n : (frame xs).next = header.next := by kernel_rfl
  unfold route
  rw [← i,← n]
  refine behavior_ok r (a := initHeader) (b := nextHeader) rfl ?_ ?_ ?_ ?_
  · rw [i]; exact ir
  · rw [n]; exact nr
  · rw [i]
    change v.fnDefs.get? (key (specialized xs).init) = _
    rw [a.defs, ((tablesAt xs).hit (targetsAt xs).init).2]
    kernel_rfl
  · rw [n]
    change v.fnDefs.get? (key (specialized xs).next) = _
    rw [a.defs, ((tablesAt xs).hit (targetsAt xs).next).2]
    kernel_rfl

#print axioms behaviorAt
run_cmd audit ``behaviorAt

theorem layoutAt (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.def_ stateId) = some checked.source.plan.state.core := by
  have same : (declared xs).types = (populatedTypes xs).types ∧
      (declared xs).opaqueTys = (populatedTypes xs).opaqueTys := by
    unfold declared
    rw [Methods.frame]
    exact ⟨rfl,rfl⟩
  refine ((layout_eq same.1 same.2 Front.layDepth).1 (.def_ stateId)).trans ?_
  kernel_rfl

#print axioms layoutAt
run_cmd audit ``layoutAt

def resultAt (xs : List Ident) (last : Log) :=
  clearEffects (lowered stateId (putLog (declared xs) last) header.init header.next header.invs)

def Routed (n : Nat) (last : Log) : Prop :=
  let v := resultAt (labels n) last
  Check.checkModelInfo (graphAt n) request.2 true false =
    .ok ({invariants := header.invs.map key, deadlock := header.deadlock},v) ∧
  Tr.behaviorOf v = .ok route ∧
  Tr.stateOf v = .ok (.def_ stateId,checked.source.plan.state.core)

theorem routed (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧ Tracks (program (labels n)).summary (capture (declared (labels n))) last := by
  let xs := labels n
  have empty : (declared xs).tyAt = {} ∧ (declared xs).refs = {} := by
    unfold declared
    rw [Methods.frame,(typedAt _).frame]
    exact ⟨rfl,rfl⟩
  obtain ⟨last,blocks,tracking,out⟩ := (program xs).recordings empty (distinctSites xs)
  rw [sourceOrder] at blocks
  obtain ⟨accepted,run⟩ := acceptAt n pos last blocks _ out 16 (by decide) (safeGraph xs)
  exact ⟨last,⟨run,behaviorAt accepted,state_ok last (layoutAt xs)⟩,tracking⟩

#print axioms routed
run_cmd audit ``routed

end F0029.Induction.Run
