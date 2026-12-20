import InstanceCollectionControl
import InstanceRefLinks

namespace F0029.Instance.Case
open _root_.Surface Schedule
open Pipeline.Surface.Tr.Fragment (headers Header headerKey RecordScope bodyLoop)
set_option maxRecDepth 32768
set_option maxHeartbeats 550000
set_option Elab.async false

def callers := items.flatMap headers
def firstCaller := callers.head (of_decide_eq_true (by kernel_rfl))
def firstTest := witness.header.assumptions.refs.head (of_decide_eq_true (by kernel_rfl))
def comparison := (Ref.parse firstCaller.2.body).get (by kernel_rfl)
def carrier := (carriers.head (of_decide_eq_true (by kernel_rfl))).1
def operand := Check.Ty.map (.def_ carrier) .int
def comparisonNotes := comparison.after operand proof.after
def compared := output pendingValues comparisonNotes

theorem ready : Ref.Ready pendingValues [[],[]] proof.after comparison operand := by
  refine ⟨⟨rfl,?_,?_,by kernel_rfl⟩,⟨rfl,?_,?_,by kernel_rfl⟩,.inr (by kernel_rfl),
    by simp [operand,Check.siblingTy.eq_def],by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  all_goals
    first
    | rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,valueTable.lookup]
    | rw [typeAt]
    kernel_rfl

theorem stage : RecordScope (Calls.schema witness) ownerId finalState := by
  have base : RecordScope (Calls.schema witness) ownerId pendingValues := by
    unfold pendingValues
    rw [Schedule.frame,assigned.built.frame]
    have d := definitions.scope
    exact ⟨⟨d.cur,d.root,d.subs,d.structs,d.types⟩,of_decide_eq_true (by kernel_rfl),
      definitions.owner,stateFields,definitions.record⟩
  exact ⟨⟨base.plain.cur,base.plain.root,base.plain.subs,base.plain.structs,base.plain.types⟩,
    base.other,base.hit,base.layout⟩

theorem callerPass :
    (Check.defineCallable firstCaller.1 none firstCaller.2).run finalState = .ok ((),compared) ∧
    Check.defineCallables.run finalState =
    (bodyLoop callers.tail []).run compared := by
  have origin : finalState.units = units := by
    change pendingValues.units = units
    unfold pendingValues
    rw [Schedule.frame,assigned.built.frame,definitions.frame]
    rfl
  have list := Family.Decl.single_loop stage (by rw [origin]; kernel_rfl) (by
    rw [origin]
    have all : items.all (Calls.simple (Calls.schema witness)) = true := by kernel_rfl
    exact fun i hi => Calls.single (List.all_eq_true.mp all i hi))
  rw [origin] at list
  have order : callers = firstCaller :: callers.tail := by kernel_rfl
  change Check.defineCallables.run finalState = (bodyLoop callers []).run finalState at list
  rw [order] at list
  refine (And.imp id (fun eq => list.trans eq)) ?_
  refine Ref.advance (ns := Fields.ids book) (h := firstCaller) (a := comparison)
    (k := .def_ carrier) (v := .int) (s := pendingValues) (ws := proof.after)
    stage valueTable.root freshLog.ty ?_
    (by kernel_rfl) (by kernel_rfl) ?_ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) ready callers.tail
  · unfold pendingValues
    rw [Schedule.frame,assigned.built.frame,definitions.frame]
    rfl
  · unfold pendingValues
    rw [Schedule.frame]
    exact (assigned.built.exact _).1.trans (by kernel_rfl)

theorem afterCaller : Check.checkModelInfo subject.1 subject.2 true false =
    Ref.continueWith callers.tail compared :=
  afterConstants.trans (Ref.next callerPass.2)

#eval (headerKey firstCaller,comparison.left.name.text,comparison.right.name.text,
  witness.sourceTests.head?)
#print axioms afterCaller
run_cmd Induction.audit ``afterCaller
end F0029.Instance.Case
