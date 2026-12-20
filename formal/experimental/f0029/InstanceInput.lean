import InstanceBodies
import FamilyTableControls
import FiniteFiles

/- One fixed graph. No renumbering, expansion to other sizes or restriction
to a single model in the file. The same input is quoted by both verifiers. -/
namespace F0029.Instance.Run
open _root_.Surface Family.Decl
open Pipeline.Surface.Tr.Fragment (Header Schema headers headerKey RecordScope)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false

elab "instanceGraph%" : term => do
  let (_,g,n) ← Finite.input
  return Lean.toExpr (g,n)

def subject : Graph × String := instanceGraph%
def checked : Machine.Checked subject.1 subject.2 :=
  (Machine.produce subject.1 subject.2).get (by decide +kernel)
def frame := checked.source.frame.header
def header := (Frame.select subject.1 subject.2).toOption.get (by kernel_rfl)
def file := subject.1.files.head (of_decide_eq_true (by kernel_rfl))
def selected := (Frame.named file.ast.items subject.2).head (of_decide_eq_true (by kernel_rfl))
def initial := Family.start subject.1 file selected

theorem plain : Family.Plain subject.1 subject.2 file selected :=
  ⟨of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl,by kernel_rfl,
   of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl⟩

theorem reader : Family.Agreement subject.1 subject.2 header.carrier.text header.labels.length frame := by
  apply Family.agree checked.source.frame (by exact plain) (by kernel_rfl)
    ⟨header.carrier,header.labels,header.atomSpan⟩ (by kernel_rfl) rfl (by kernel_rfl)
    (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) rfl (by kernel_rfl)
  intro x hx
  have yes : header.labels.all (fun a =>
      !(Induction.Parametric.declarationsIn subject.1).contains a.text) = true := by kernel_rfl
  simpa using List.all_eq_true.mp yes x hx

theorem checker :
    Check.checkModelInfo subject.1 subject.2 true false = Family.finish initial :=
  plain.checker (by kernel_rfl) (by kernel_rfl)
    (Family.resolve plain.unique (by kernel_rfl) (by kernel_rfl) plain.slots)

def plan := (Family.Decl.plan header.carrier.text file.ast.items).get (by kernel_rfl)
def state : Schema := ⟨header.init.owner.text,[],[]⟩
def idx := (plan.names.lookup state.state).get (by kernel_rfl)
def typed := plan.result file.ast.items header.labels initial
def methods := file.ast.items.flatMap headers
def declared := methods.foldl (Methods.install plan.names idx) typed

theorem types : Typed plan.names initial typed :=
  type_passes (g := subject.1) (f := file) (m := selected) (p := plan) header
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem scope : RecordScope state idx typed := by
  refine ⟨types.scope.toPlainScope,of_decide_eq_true (by kernel_rfl),?_,?_⟩
  · rw [types.scope.names]; kernel_rfl
  · let fields := match typed.types[idx]? with
      | some ⟨_,.struct fs⟩ => fs
      | _ => []
    exact ⟨fields,by kernel_rfl⟩

theorem tables : Tables plan.names idx methods initial declared :=
  table_passes (hs := methods) types rfl rfl rfl rfl scope (by kernel_rfl)
    rfl (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)

theorem start : Start state plan.names idx methods declared := by
  unfold declared
  rw [Methods.frame]
  refine ⟨⟨⟨scope.plain.cur,scope.plain.root,scope.plain.subs,scope.plain.structs,
    scope.plain.types⟩,scope.other,scope.hit,scope.layout⟩,?_,?_,?_,?_,by kernel_rfl,by kernel_rfl,?_,?_⟩
  all_goals rw [types.frame]
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | kernel_rfl

theorem targets : Targets plan.names idx methods header :=
  ⟨of_decide_eq_true (by kernel_rfl),by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

/-- Keep the body log abstract, but retain the actual declaration tables
and model-reference writes for the production translator. -/
def afterChecks (l : Log) : Check.St :=
  lowered idx (putLog declared l) header.init header.next header.invs

def Completed : Prop :=
  ∃ l, Accepted methods header initial declared (putLog declared l) (afterChecks l)

run_cmd Induction.audit ``reader
run_cmd Induction.audit ``checker
run_cmd Induction.audit ``tables
run_cmd Induction.audit ``start
run_cmd Induction.audit ``targets
end F0029.Instance.Run
