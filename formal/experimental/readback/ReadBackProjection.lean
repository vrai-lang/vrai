import ReadBackSource

/- Source-only specialization for one keyed integer-payload interface.
   This intermediate graph is an input to the F0029 evidence producer.
   Only the original graph can supply the invocation and source sites. -/
namespace F0029.RustSearch.ReadBack.Keyed
open _root_.Surface

def localRef (x : Ident) (s : Span) : Expr := .mk (.path ⟨[x],s⟩) s

def bind (x : Ident) (e : Expr) (s : Span) : Stmt :=
  .let_ (.mk (.path ⟨[x],x.span⟩) x.span) none e s

def operation (l : Layout) (name : Ident) : Option FnItem := do
  let [f] := l.binding.ops.filter (·.name.text == name.text) | none
  guard (f.kind == .action && !f.isSpec && f.typeParams.isEmpty)
  return f

def payload (l : Layout) (f : FnItem) : Option Expr := do
  let .mk [] (.mk (.struct ⟨[s],_⟩ [] [(field,some e)] none) _) _ := f.body | none
  guard (s.text == l.handler && field.text == l.payload)
  return e

/-- No capture under local binders. Only scalar literals, the receiver's
    unique field and the operation's own argument may appear at leaves. -/
def leaf (l : Layout) (receiver : Ident) (arg : Option (Ident × Ident)) : Expr → Option Expr
  | e@(.mk (.int _) _) => some e
  | .mk (.field (.mk .selfValue _) f) s =>
    if f.text == l.payload then some (localRef receiver s) else none
  | .mk (.path ⟨[x],_⟩) s => do
    let (formal,actual) ← arg
    guard (x.text == formal.text)
    return localRef actual s
  | _ => none

def scalar (l : Layout) (receiver : Ident) (arg : Option (Ident × Ident)) :
    Expr → Option Expr
  | .mk (.binary op a b) s => do
    return .mk (.binary op (← leaf l receiver arg a) (← leaf l receiver arg b)) s
  | e => leaf l receiver arg e

def startAction (l : Layout) (column : String) (f : FnItem) : Option FnItem := do
  let .mk [.let_ (.mk (.path ⟨[h],_⟩) _) none
    (.mk (.call (.mk (.path ⟨[iface,ctor],_⟩) _) []) _) _]
    (.mk (.struct owner [] fields none) s) b := f.body | none
  guard (iface.text == l.iface)
  let op ← operation l ctor
  guard (op.params.isEmpty && op.selfParam.isNone)
  let init ← payload l op
  let .mk (.int _) _ := init | none
  let fs ← fields.mapM fun (name,value) => do
    if name.text != column then
      let some (.mk (.int _) _) := value | none
      return (name,value)
    let some (.mk (.mapOf key body [binder]) sp) := value | none
    let .mk (.mk (.path ⟨[k],_⟩) _) (.type ty) _ := binder | none
    guard (simple ty == some l.key && SourceSem.localName key == some k.text &&
      h.text != k.text && SourceSem.localName body == some h.text)
    return (name,some (Expr.mk (.mapOf key init [binder]) sp))
  return {f with body := .mk [] (.mk (.struct owner [] fs none) s) b}

def commit (column : String) (key cell v answer : Ident) : Expr → Bool
  | .mk (.struct _ [] fs (some (.mk .selfValue _))) _ =>
    fs.any (·.1.text == column) && fs.all fun (field,value) =>
      if field.text == column then match value with
        | some (.mk (.method table op [.mk none k, .mk none g]) _) =>
          SourceSem.selfField table == some column && op.text == "update" &&
          SourceSem.localName k == some key.text && SourceSem.localName g == some cell.text
        | _ => false
      else match value.bind SourceSem.localName with
        | some x => x == v.text || x == answer.text
        | none => false
  | _ => false

/-- Evaluate the keyed lookup once, even if the write ignores the old
    payload. The read returns its unchanged receiver and a scalar. -/
def worker (l : Layout) (column : String) (f : FnItem) : Option FnItem := do
  let [.mk key kt _] := f.params | none
  let .mk [test@(.require ..),value@(.let_ (.mk (.path ⟨[v],_⟩) _) none _ _),
    .let_ (.mk (.path ⟨[h],_⟩) _) none
      (.mk (.method recv w [.mk none arg]) _) ws,
    .let_ (.mk (.tuple [.mk (.path ⟨[g],_⟩) _,.mk (.path ⟨[x],_⟩) _]) _) none
      (.mk (.method handle r []) _) rs] result bs := f.body | none
  let .mk (.index table k) sp := recv | none
  let old : Ident := ⟨"$cell",sp⟩
  guard (Machine.distinct ([key,v,old,h,g,x].map (·.text)) && simple kt == some l.key &&
    SourceSem.selfField table == some column && SourceSem.localName k == some key.text &&
    SourceSem.localName arg == some v.text && SourceSem.localName handle == some h.text &&
    commit column key g v x result)
  let write ← operation l w
  let read ← operation l r
  let [.mk formal ty _] := write.params | none
  guard (simple ty == some "Int" && read.params.isEmpty && write.selfParam.isSome &&
    read.selfParam.isSome)
  let .mk [] (.mk (.tuple [.mk .selfValue _,ans]) _) _ := read.body | none
  let stored ← scalar l old (some (formal,v)) (← payload l write)
  let got ← scalar l h none ans
  return {f with body := .mk [test,value,bind old recv sp,bind h stored ws,
    bind g handle rs,bind x got rs] result bs}

end F0029.RustSearch.ReadBack.Keyed
