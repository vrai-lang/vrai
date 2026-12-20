import FamilyMapField
import FamilyGuard

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def invocation := (invocation? actor.tail).get (by kernel_rfl)
def calleeRef := {syntaxHeader.next with member := invocation.method}
def calleeHeader := (source methods calleeRef).get (by kernel_rfl)
def guarded := (guarded? calleeHeader.2).get (by kernel_rfl)

def memberCx (s : Check.St) :=
  inside (callerCx s) (key calleeRef) calleeHeader.2.name.text "self"
def bodyCx (s : Check.St) := (memberCx s).bind guarded.x.text

theorem calleeSignature : signature schema.names stateId methods calleeRef =
    some (.action [.def_ stateId,.def_ carrierId] (.def_ stateId)) := by kernel_rfl

theorem lookupAt {s : Check.St} {xs}
    (tables : TranslationState s (declared xs)) (plain : Ordinary s)
    (book : entriesAt s = annotations xs) :
    ActionLookup (callerCx s) invocation (key calleeRef) calleeHeader.2 stateId carrierId stateShape := by
  have hits := (tablesAt xs).hit calleeSignature
  refine ⟨?_,?_,by kernel_rfl,?_,by kernel_rfl,?_,by kernel_rfl,
    same_layout tables (layoutAt xs),same_layout tables (carrierLayout xs)⟩
  · exact (ordinary_reads (cx := callerCx s) plain book invocation.method.span).2.1.trans
      (by kernel_rfl)
  · change s.fnDefs.get? _ = _
    rw [tables.definitions,hits.2]
    kernel_rfl
  · change s.callables.get? _ = _
    rw [tables.calls,hits.1]
  · change s.fxOps.lookup _ = _
    rw [tables.ops,noOps]
    rfl

def paramVar := key calleeRef ++ "." ++ guarded.x.text
def updateEnv := actorEnv.extend paramVar .atom

def translateBody (s : Check.St) :=
  trBlockA 991 .empty updateEnv (bodyCx s) (fun γ => Ta .empty γ stateShape)
    (Alg.act .empty stateShape) (Out.top stateShape) guarded.stmts guarded.value

theorem inlineAt {s : Check.St} {xs}
    (tables : TranslationState s (declared xs)) (plain : Ordinary s)
    (book : entriesAt s = annotations xs) :
    armTail stateShape (Pipeline.Model.selfTy stateShape) (stepCx s) actor = (do
      return Ta.letAct paramVar (variableAt boundActor) (← translateBody s)) := by
  have arg := (ordinary_reads (cx := stepCx s) plain book invocation.q).2.1
  have hit := lookupAt tables plain book
  exact arm_call (a := actor) (s := s) (k := key header.next) (name := nextHeader.2.name.text)
    (Γ := Pipeline.Model.selfTy stateShape) invocation guarded (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) hit plain (arg.trans (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl) boundActor

#print axioms inlineAt
run_cmd audit ``inlineAt
end F0029.Induction.Run
