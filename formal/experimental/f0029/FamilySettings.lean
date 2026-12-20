import FamilyComponents

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem Components.readers {s n} (c : Components n s) (pos : 0 < n) :
    Family.Reads s (frame (labels n)) := by
  obtain ⟨u,v,accepted,run⟩ := checkerAcceptance n pos
  have same : s = {v with effects := []} :=
    congrArg Prod.snd (Except.ok.inj (c.check.symm.trans run))
  refine Family.readFrame s _ ⟨header.carrier,labels n,header.atomSpan⟩ rfl
    (by kernel_rfl) (by kernel_rfl) ?_
  rw [same]
  exact (congrArg Check.ResolvedModel.entries accepted.model).trans (by kernel_rfl)

structure Settings (s : Check.St) : Prop where
  stateful : stateless s = false
  invs : Family.requests s = header.invs.map Frame.Ref.expr
  deadlock : deadlockOf s = .ok header.deadlock
  assumptions : setting s "assumptions" = none
  fairness : setting s "fairness" = none
  constraints : setting s "constraints" = none
  steps : setting s "step_constraints" = none
  props : setting s "step_properties" = none
  terminal : setting s "terminal" = none
  temporal : setting s "properties" = none
  inductiveInv : setting s "inductive" = none
  rankings : setting s "rankings" = none
  entries : ∃ xs, Tr.entriesOf s = (frame xs).entries

theorem settings {s n} (c : Components n s) (pos : 0 < n) : Settings s := by
  have reads := c.readers pos
  have e : Tr.entriesOf s = (frame (labels n)).entries := by
    rw [Tr.entriesOf,reads.expanded]
    rfl
  refine ⟨reads.stateful,reads.ordered.trans (by kernel_rfl),reads.policy.trans (by kernel_rfl),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨_,e⟩⟩ <;> rw [setting,e] <;> kernel_rfl

#print axioms settings
run_cmd audit ``settings
end F0029.Induction.Run
