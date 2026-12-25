import ScalarCompile
import ModelCheck

namespace B1.V1.Receiver.Terminal
open Surface F0029

structure Helper where
  target : Nat
  decl : FnItem
  size : Size

structure Invocation where
  helper : Helper
  member : Ident
  receiver : Span
  call : Span

def resolve (hs : List Helper) : Expr → Option Invocation
  | .mk (.method (.mk .selfValue recv) key []) site => do
    let [h] := hs.filter (·.decl.name.text == key.text) | none
    return ⟨h,key,recv,site⟩
  | _ => none

-- No binding of formals, synthetic argument names or continuation.
theorem expand (l : Machine.Layout) (hs : List Machine.Helper) (xs : List String)
    (m : Ident) (recv site : Span) (n : Nat) (h : Machine.Helper)
    (hit : hs.find? (·.key == m.text) = some h) (zero : h.params = []) :
    Machine.walk hs true (n+1) l xs (.mk (.method (.mk .selfValue recv) m []) site) =
      some h.body := by
  rw [Machine.walk]
  simp [Machine.invoke,hit,zero,guard]

def update (env : Lex.Env) (f : FnItem) : Option Size := do
  let .mk [.require test _]
      (.mk (.struct ⟨[owner],_⟩ [] [(key,some rhs)] (some (.mk .selfValue _))) _) _ :=
    f.body | none
  guard (["Self",env.record].contains owner.text && env.fields.any (·.name == key.text))
  guard ((← Lex.resolve 127 env false test).kind == .flag)
  let condition ← measure [] 127 false true test
  let (v,q) ← Extension.read env [] true 127 rhs
  guard (v.kind == .int)
  return node [node [condition],node [node [q],leaf] true]

def Invocation.charge (i : Invocation) : Size :=
  {callSize i.helper.size [leaf] with action := 1 + i.helper.size.action}

structure Reading where
  layout : B1.Layout
  actions : List FnItem
  calls : List Invocation
  cost : Cost
  bounded : Within cost

def admit (g : Graph) (call : Scope.Invocation) : Option Reading := do
  let h ← B1.header g call
  let l ← h.layout call
  guard (B1.ordered l && (globals h.items).isEmpty &&
    Lex.distinct [h.state.name.text,h.selected.name.text] &&
    Lex.distinct (h.methods.map (·.name.text)))
  let fields ← h.state.fields.mapM fun f => do
    guard (B0.namedType "Int" f.ty)
    return Lex.Binder.mk f.name.text f.name.span .int
  guard (Lex.distinct (fields.map (·.name)))
  let env : Lex.Env := ⟨h.state.name.text,fields,[],[],true⟩
  guard (h.methods.all fun f => !f.isSpec && f.typeParams.isEmpty && f.params.isEmpty &&
    Lex.allowed f.name.text && (if f.name.text == h.init then f.selfParam.isNone
      else f.selfParam.map (·.mode) == some .move) &&
    (if f.kind == .action then B0.namedType h.state.name.text f.ret
      else f.kind == .fn && B0.namedType "Bool" f.ret))
  let actions := h.methods.filter (·.kind == .action)
  let init ← actions.find? (·.name.text == h.init)
  let next ← actions.find? (·.name.text == h.next)
  let [pred] := h.methods.filter (·.kind == .fn) | none
  let [req] := h.inv.invariants | none
  guard (req.key == [h.state.name.text,pred.name.text])
  let _ ← Lex.method h {env with receiver := false} init
  let initial ← bodySize [] init
  let .mk [] invariant _ := pred.body | none
  let (v,q) ← Extension.read env [] true 127 invariant
  guard (v.kind == .flag)
  let rest := actions.zipIdx.filter fun (f,_) => ![h.init,h.next].contains f.name.text
  let helpers ← rest.mapM fun (f,i) => do return Helper.mk i f (← update env f)
  let .mk [] (.mk (.any [] (.arms arms)) _) _ := next.body | none
  guard (!arms.isEmpty && decide (arms.length ≤ 128))
  let calls ← arms.mapM (resolve helpers)
  let roots := [initial,node [q],node [node (calls.map Invocation.charge) true]]
  let cost := total fields.length 0 (roots ++ helpers.map Helper.size)
  if ok : within cost = true then
    return ⟨l,actions,calls,cost,within_iff.mp ok⟩
  else none

end B1.V1.Receiver.Terminal
