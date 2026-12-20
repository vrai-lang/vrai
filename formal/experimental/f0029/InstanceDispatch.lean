import InstanceInput

namespace F0029.Instance.Run
open _root_.Surface Family.Decl
open Pipeline.Surface.Tr.Fragment (Header headerKey)
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def entry (h : Header) := enterBody plan.names idx h declared
def carrier := (plan.names.lookup header.carrier.text).get (by kernel_rfl)

abbrev Part := Segment plan.names idx declared

def next := (source methods header.next).get (by kernel_rfl)
theorem active : Active (entry next) state.state (key header.next) idx := by
  apply active_entry start next _ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  unfold declared
  rw [Methods.frame,types.frame]
  rfl

theorem call {m : Ident} {c : Check.Callable}
    (sig : signature plan.names idx methods {header.next with member := m} = some c) :
    (entry next).callables.get? (methodName state.state m) = some c :=
  (tables.hit sig).1

attribute [local irreducible] arms Check.stepAt Check.stepBlockAt Check.stepBranchAt

def dispatch : Part [next] := by
  refine Segment.action (caller := key header.next) next (by kernel_rfl) (by kernel_rfl) ?_
  have atoms : (entry next).types[carrier]? =
      some ⟨header.carrier.text,.atoms (header.labels.map Ident.text)⟩ := by
    unfold entry declared
    rw [Methods.frame]
    kernel_rfl
  have sc := scope_entry tables.scope idx next
  change Derivation (entry next) _ (entry next).body.scopes (Check.stepBlockAt checkDepth _ _)
  repeat' first
    | refine bodyStep ?_
    | refine chooseOne sc active.toRoot atoms (by kernel_rfl) ?_
    | refine choices ?_
    | refine addArm ?_ ?_
    | exact emptyArms
    | refine Family.Decl.branch (by kernel_rfl) ?_
    | exact call0 active (call (by kernel_rfl))
    | exact call1 active (t := .def_ carrier) (by kernel_rfl) (call (by kernel_rfl))

run_cmd Induction.audit ``dispatch
end F0029.Instance.Run
