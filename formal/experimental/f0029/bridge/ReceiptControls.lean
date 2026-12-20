import ReceiptJoint

namespace F0029.Bridge
open Induction.Run RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem uniqueSelection {g name opts b d} {c : Machine.Checked g name}
    (a : Selected c opts b) (e : Selected c opts d) : b = d :=
  Option.some.inj (a.admitted.symm.trans e.admitted)

/-- Attempt to reuse the original strict call with a different entry in
    the classifier's binding. Compare actual occurrence identities, not counts. -/
theorem rejectBinding :
    let b := expected
    let selected := Selected target call.options
    ¬ selected { b with mode := .proofOnly } ∧
    ¬ selected { b with options := b.options.reverse } ∧
    ¬ selected { b with invariants := [] } ∧
    ¬ selected { b with invariants := b.invariants ++ b.invariants } ∧
    ¬ selected { b with invariants := b.invariants.map fun q => {q with index := q.index+1} } ∧
    ¬ selected { b with invariants := b.invariants.map fun q => {q with lo := q.lo+1} } ∧
    ¬ selected { b with slots := .generated :: b.slots } ∧
    ¬ selected { b with deadlock := .absent } := by
  dsimp only
  repeat' apply And.intro
  all_goals
    intro bad
    exact (of_decide_eq_true (by kernel_rfl) : expected ≠ _) (uniqueSelection selectedAnchor bad)

def Corruptions (p : Packet) (g : _root_.Surface.Graph) (m : String)
    (opts : Options) (h : Frame.Input) : Prop :=
  let ok := fun q => Matches q g m opts h
  ¬ ok {p with id := {p.id with model := ""}} ∧
  ¬ ok {p with graph := {p.graph with files := []}} ∧
  ¬ ok {p with options := p.options.reverse} ∧
  ¬ ok {p with requests := []} ∧
  ¬ ok {p with requests := p.requests ++ p.requests} ∧
  ¬ ok {p with requests := p.requests.map fun r => {r with name := ""}} ∧
  ¬ ok {p with requests := p.requests.map fun r => {r with occurrence := r.occurrence+1}} ∧
  ¬ ok {p with requests := p.requests.map fun r => {r with position := r.position+1}}

macro "reject_packet_changes" : tactic => `(tactic| (
  unfold Corruptions
  dsimp only
  repeat' apply And.intro
  · intro h; exact (of_decide_eq_true (by kernel_rfl) : _ ≠ _) h.model
  · intro h; exact (of_decide_eq_true (by kernel_rfl) : _ ≠ _)
      (congrArg (fun g : _root_.Surface.Graph => g.files.length) h.graph)
  · intro h; exact (of_decide_eq_true (by kernel_rfl) : _ ≠ _) h.settings
  all_goals intro h; exact (of_decide_eq_true (by kernel_rfl) : _ ≠ _) h.ordered))

#print axioms rejectBinding
run_cmd Induction.audit ``rejectBinding
end F0029.Bridge
