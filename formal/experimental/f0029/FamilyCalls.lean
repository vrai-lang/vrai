import FamilyMapField
import FamilyAlternatives

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def branch? (e : SExpr) (i : Nat) :=
  match e with
  | .mk (.any [] (.arms es)) _ => es[i]?
  | _ => none

def refOf (a : Invocation) := {syntaxHeader.next with member := a.method}

variable {s : Check.St} {xs : List Ident}

theorem actionFound (r : Recorded (callerCx s) (declared xs) (annotations xs))
    (a : Invocation) (f : _root_.Surface.FnItem)
    (sig : signature schema.names stateId methods (refOf a) =
      some (.action [.def_ stateId,.def_ carrierId] (.def_ stateId)))
    (res : (annotations xs).res (slot a.method.span) = some (.fn (key (refOf a))))
    (defn : (source methods (refOf a)).map (fun h => (h.2,0)) = some (f,0))
    (kind : f.kind = .action) (self : f.selfParam.isSome = true)
    (stack : (callerCx s).stack.contains (key (refOf a)) = false) :
    ActionLookup (callerCx s) a (key (refOf a)) f stateId carrierId stateShape := by
  have hits := (tablesAt xs).hit sig
  refine ⟨r.use res,?_,kind,?_,self,?_,stack,same_layout r.tables (layoutAt xs),
    same_layout r.tables (carrierLayout xs)⟩
  · rw [r.tables.definitions,hits.2,defn]
  · rw [r.tables.calls,hits.1]
  · rw [r.tables.ops,noOps]
    rfl

#print axioms actionFound
run_cmd audit ``actionFound
end F0029.Induction.Run
