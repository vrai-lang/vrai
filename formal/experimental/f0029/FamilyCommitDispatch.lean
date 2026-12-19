import FamilyCommitInit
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

def prepCall := (branch? actor.tail 0 >>= invocation?).get (by kernel_rfl)
def decideCall := (branch? actor.tail 1 >>= invocation?).get (by kernel_rfl)
def refOf (a : Invocation) := {header.next with member := a.method}
def prepFn := ((source methods (refOf prepCall)).get (by kernel_rfl)).2
def decideFn := ((source methods (refOf decideCall)).get (by kernel_rfl)).2
def prep := (guarded? prepFn).get (by kernel_rfl)

def decision? (i : Nat) : Option Guarded := do
  let .mk _ tail _ := decideFn.body
  let .mk (.block b) _ ← branch? tail i | none
  guarded? {decideFn with body := b}

def commitArm := (decision? 0).get (by kernel_rfl)
def abortArm := (decision? 1).get (by kernel_rfl)

def methodCx (s : Check.St) (a : Invocation) (f : _root_.Surface.FnItem) (x : Ident) :=
  (inside (callerCx s) (key (refOf a)) f.name.text "self").bind x.text

def prepCx (s : Check.St) := methodCx s prepCall prepFn prep.x
def decideCx (s : Check.St) := methodCx s decideCall decideFn commitArm.x
def prepVar := key (refOf prepCall) ++ "." ++ prep.x.text
def decideVar := key (refOf decideCall) ++ "." ++ commitArm.x.text
def prepEnv := actorEnv.extend prepVar .atom
def decideEnv := actorEnv.extend decideVar .atom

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

theorem dispatch (r : Recorded (callerCx s) (declared xs) (annotations xs))
    {a : Ta .empty prepEnv stateShape} {b c : Ta .empty decideEnv stateShape}
    (first : BlockAct (prepCx s) 989 prep.body a)
    (yes : BlockAct (decideCx s) 985 commitArm.body b)
    (no : BlockAct (decideCx s) 985 abortArm.body c) :
    armTail stateShape (Pipeline.Model.selfTy stateShape) (stepCx s) actor =
      .ok (Ta.any [Ta.letAct prepVar (variableAt boundActor) a,
        Ta.letAct decideVar (variableAt boundActor) (Ta.any [b,c])]) := by
  have hit := actionFound r prepCall prepFn (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  have hit' := actionFound r decideCall decideFn (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  have decide : BlockAct (decideCx s) 989 decideFn.body (Ta.any [b,c]) := by
    refine tail_block ?_
    refine alternatives ?_ ?_
    · exact as_block yes
    · exact as_block no
  have left := actor_call (d := 986) hit r.plain r.unit (r.use (by kernel_rfl)) rfl
    (by kernel_rfl) (by kernel_rfl) boundActor (show prepFn.params = prep.params by kernel_rfl)
    (show prepFn.body = prep.body by kernel_rfl) a first
  have right := actor_call (d := 986) hit' r.plain r.unit (r.use (by kernel_rfl)) rfl
    (by kernel_rfl) (by kernel_rfl) boundActor (show decideFn.params = commitArm.params by kernel_rfl)
    rfl (Ta.any [b,c]) decide
  unfold armTail
  exact alternatives (p := actor.tail.sp) left right

#print axioms dispatch
run_cmd audit ``dispatch
end F0029.Induction.Run
