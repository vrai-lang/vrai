import InstanceFieldCase

/- The snapshot store has two adjacent equal-typed fields and two
secondary atom domains. Neither change disturbs the erased layout. -/
namespace F0029.Instance.Case
open _root_.Surface _root_.Surface.Check Fields
open Pipeline.Surface.Front (lay layDepth)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def labelsOf (s : St) : List String := match s.types[ownerId]? with
  | some ⟨_,.struct fs⟩ => fs.map Check.Field.name
  | _ => []

def nominalOf (s : St) := describe s (primary witness) 32 (.def_ ownerId)

def swapped : St := match stateFields.reverse with
  | a :: b :: rest =>
    Family.Decl.install ownerId (.struct (b :: a :: rest).reverse) populated
  | _ => populated

def retargeted : St := match stateFields with
  | ⟨key,.map k (.option _)⟩ :: tx@⟨_,.set t⟩ :: rest =>
    Family.Decl.install ownerId (.struct (⟨key,.map k (.option t)⟩ :: tx :: rest)) populated
  | _ => populated

theorem rejectOrder :
    lay swapped layDepth (.def_ ownerId) = some witness.state.core ∧
    nominalOf swapped = some (.named witness.owner witness.state) ∧
    labelsOf populated ≠ labelsOf swapped ∧
    defineTypes.run (before subject.1 file model units book constants) ≠ .ok ((),swapped) := by
  have changed : labelsOf populated ≠ labelsOf swapped := of_decide_eq_true (by kernel_rfl)
  refine ⟨by kernel_rfl,by kernel_rfl,changed,?_⟩
  intro h
  exact changed (congrArg (fun x => labelsOf x.2) (Except.ok.inj (definitions.success.symm.trans h)))

theorem rejectIdentity :
    lay retargeted layDepth (.def_ ownerId) = some witness.state.core ∧
    labelsOf populated = labelsOf retargeted ∧
    nominalOf retargeted ≠ some (.named witness.owner witness.state) ∧
    defineTypes.run (before subject.1 file model units book constants) ≠ .ok ((),retargeted) := by
  have changed : nominalOf retargeted ≠ some (.named witness.owner witness.state) :=
    of_decide_eq_true (by kernel_rfl)
  refine ⟨by kernel_rfl,by kernel_rfl,changed,?_⟩
  intro h
  have same := congrArg (fun x => nominalOf x.2) (Except.ok.inj (definitions.success.symm.trans h))
  exact changed (same.symm.trans definitions.nominal)

#print axioms rejectOrder
#print axioms rejectIdentity
run_cmd Induction.audit ``rejectOrder
run_cmd Induction.audit ``rejectIdentity
end F0029.Instance.Case
