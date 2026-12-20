import FamilyCalls
import FamilyPreparedRanges
import FamilyDispatchTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

abbrev SelfEnv := Pipeline.Model.selfTy stateShape
abbrev Step := Ta .empty SelfEnv stateShape
abbrev ActorStep := Ta .empty actorEnv stateShape

structure Site where
  call : Invocation
  fn : _root_.Surface.FnItem
  g : Guarded

def site? (i : Nat) : Option Site := do
  let a ← branch? actor.tail i >>= invocation?
  let (_,f) ← source methods (refOf a)
  return ⟨a,f,← guarded? f⟩

def Site.cx (a : Site) (s : Check.St) :=
  (inside (callerCx s) (key (refOf a.call)) a.fn.name.text "self").bind a.g.x.text
def Site.param (a : Site) := key (refOf a.call) ++ "." ++ a.g.x.text
def Site.env (a : Site) := actorEnv.extend a.param .atom
def Site.Action (a : Site) := Ta .empty a.env stateShape
def Site.wrap (a : Site) (u : a.Action) : ActorStep := Ta.letAct a.param (variableAt boundActor) u

def receive := (site? 0).get (by kernel_rfl)
def prepareRM := (site? 1).get (by kernel_rfl)
def chooseRM := (site? 2).get (by kernel_rfl)
def commitRM := (site? 3).get (by kernel_rfl)
def abortRM := (site? 4).get (by kernel_rfl)

structure Global where
  p : Span
  method : Ident
  q : Span
  fn : _root_.Surface.FnItem
  guard : SExpr
  test : Span
  value : SExpr
  outer : Span

def global? (i : Nat) : Option Global := do
  let .mk _ tail _ := nextHeader.2.body
  let .mk (.method (.mk .selfValue p) m []) q ← branch? tail i | none
  let (_,f) ← source methods {header.next with member := m}
  let .mk [.require g t] v z := f.body | none
  return ⟨p,m,q,f,g,t,v,z⟩

def Global.ref (a : Global) := {header.next with member := a.method}
def Global.cx (a : Global) (s : Check.St) := inside (stepCx s) (key a.ref) a.fn.name.text "self"
def Global.body (a : Global) := _root_.Surface.Block.mk [.require a.guard a.test] a.value a.outer
def commitTM := (global? 0).get (by kernel_rfl)
def abortTM := (global? 1).get (by kernel_rfl)

variable {s : Check.St} {xs : List Ident}

theorem globalFound (r : Ready (stepCx s) xs) (a : Global)
    (sig : signature schema.names stateId methods a.ref =
      some (.action [.def_ stateId] (.def_ stateId)))
    (res : (annotations xs).res (slot a.method.span) = some (.fn (key a.ref)))
    (defn : (source methods a.ref).map (fun h => (h.2,0)) = some (a.fn,0))
    (kind : a.fn.kind = .action) (self : a.fn.selfParam.isSome = true)
    (params : a.fn.params = [])
    (stack : (stepCx s).stack.contains (key a.ref) = false)
    (eq : a.fn.body = a.body) {u : Step} (body : BlockAct (a.cx s) 994 a.body u) :
    Act (stepCx s) 997 (send a.p a.method [] a.q) u := by
  have hits := (tablesAt xs).hit sig
  refine global_call (r.use res) ?_ kind ?_ self params ?_ stack
    (same_layout r.tables (layoutAt xs)) (r.no _) rfl (by kernel_rfl) ?_
  · rw [r.tables.definitions,hits.2,defn]
  · rw [r.tables.calls,hits.1]
  · rw [r.tables.ops,noOps]
    rfl
  · rw [eq]
    exact body

#print axioms globalFound
run_cmd audit ``globalFound
end F0029.Induction.Run
