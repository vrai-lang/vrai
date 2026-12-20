import ReceiptRealized
import ReceiptGeneratedControls

namespace F0029.Bridge.Generated.Control
open Induction.Run Pipeline Pipeline.Surface TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000
set_option Elab.async false

theorem acceptedOutcomes (n : Nat) (pos : 0 < n) :
    ∃ t, Tr.accept (graphAt n) request.2 = .ok t ∧
      Family.OutcomesAgree t.meaning.model (instanceAtSize n pos).source := by
  obtain ⟨t,ok,same⟩ := realized n pos
  exact ⟨t,ok,by rw [same]; exact correspondence n pos⟩

/-- Literal agreement with the meaning returned by the production reader. -/
def Realizes (n : Nat) (m : Model) : Prop :=
  ∃ t, Tr.accept (graphAt n) request.2 = .ok t ∧ t.meaning.model = m

theorem unique {n : Nat} (pos : 0 < n) {m : Model} (hit : Realizes n m) :
    m = candidate n := by
  obtain ⟨a,x,rfl⟩ := hit
  obtain ⟨b,y,rfl'⟩ := realized n pos
  exact (congrArg (fun t => t.meaning.model) (Except.ok.inj (x.symm.trans y))).trans rfl'

-- Change one aspect of the proposed translation at a time. Preserve
-- every alternative and its position, including all global calls.
def editActors (f : Var → TypedTLA.Expr → Action → Action) : Action → Action
  | .any as => .any (as.map fun a => match a with
    | .oneOf x dom body => f x dom body
    | other => other)
  | a => a

def emptyDomain := editActors fun x _ body => .oneOf x .setEmpty body
def flippedGuard := editActors fun x dom body => .oneOf x dom (match body with
  | .letAct y arg (.req guard rest) => .letAct y arg (.req (.not guard) rest)
  | other => other)

def firstActor : Action → Option (TypedTLA.Expr × TypedTLA.Expr)
  | .any as => as.findSome? fun a => match a with
    | .oneOf _ dom (.letAct _ _ (.req guard _)) => some (dom,guard)
    | _ => none
  | _ => none

theorem rejectDomain (n : Nat) (pos : 0 < n) :
    ¬ Realizes n {candidate n with next := emptyDomain (candidate n).next} := by
  intro bad
  have eq := congrArg (fun m => (firstActor m.next).map Prod.fst) (unique pos bad)
  have changed : (firstActor (emptyDomain (candidate n).next)).map Prod.fst =
      some .setEmpty := by kernel_rfl
  have real : (firstActor (candidate n).next).map Prod.fst =
      some (Machine.atoms (List.range n)) := by kernel_rfl
  have wrong := Option.some.inj (changed.symm.trans (eq.trans real))
  cases h : List.range n with
  | nil => have := congrArg List.length h; simp at this; omega
  | cons i is => rw [h] at wrong; contradiction

theorem rejectGuard (n : Nat) (pos : 0 < n) :
    ¬ Realizes n {candidate n with next := flippedGuard (candidate n).next} := by
  intro bad
  have eq := congrArg (fun m => (firstActor m.next).map Prod.snd) (unique pos bad)
  let test := ((firstActor (candidate n).next).map Prod.snd).getD (.boolLit true)
  have real : (firstActor (candidate n).next).map Prod.snd = some test := by kernel_rfl
  have changed : (firstActor (flippedGuard (candidate n).next)).map Prod.snd =
      some (.not test) := by kernel_rfl
  have wrong := congrArg sizeOf (Option.some.inj (changed.symm.trans (eq.trans real)))
  simp at wrong

theorem rejectOrder (n : Nat) (pos : 0 < n) :
    ¬ Realizes n {candidate n with invs := (candidate n).invs.reverse} := by
  intro bad
  have different : (candidate n).invs.reverse ≠ (candidate n).invs :=
    of_decide_eq_true (by kernel_rfl)
  exact different (congrArg Model.invs (unique pos bad))

theorem rejectPolicy (n : Nat) (pos : 0 < n) :
    ¬ Realizes n {candidate n with deadlock := !(candidate n).deadlock} := by
  intro bad
  have eq : (!(candidate n).deadlock) = (candidate n).deadlock :=
    congrArg Model.deadlock (unique pos bad)
  simp at eq

-- Independently challenge the comparison used before realization. Policy
-- has its own correspondence obligation, outside Pattern.Compared.
theorem templateChecks :
    ¬ Pattern.Compared source {proposal with next := emptyDomain proposal.next} ∧
    ¬ Pattern.Compared source {proposal with next := flippedGuard proposal.next} ∧
    ¬ Pattern.Compared source {proposal with invs := proposal.invs.reverse} := by
  refine ⟨fun bad => ?_,fun bad => ?_,fun bad => ?_⟩
  · exact (Bool.false_ne_true ((show _ = false by kernel_rfl).symm.trans bad.step))
  · exact (Bool.false_ne_true ((show _ = false by kernel_rfl).symm.trans bad.step))
  · exact (Bool.false_ne_true ((show _ = false by kernel_rfl).symm.trans bad.predicates))

#print axioms acceptedOutcomes
#print axioms templateChecks
run_cmd Induction.audit ``acceptedOutcomes
run_cmd Induction.audit ``templateChecks
#print axioms rejectDomain
#print axioms rejectGuard
#print axioms rejectOrder
#print axioms rejectPolicy
run_cmd Induction.audit ``rejectDomain
run_cmd Induction.audit ``rejectGuard
run_cmd Induction.audit ``rejectOrder
run_cmd Induction.audit ``rejectPolicy
end F0029.Bridge.Generated.Control
