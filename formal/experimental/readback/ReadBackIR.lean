import ReadBackSource

namespace F0029.RustSearch.ReadBack
open SpockIR

/-- Follow the actual map type at the source position. Both handlers can be
    present in the same program, and their TyIds vary with the selected model. -/
structure Nominal where
  keyId : TypeId
  handlerId : TypeId
  keyTy : TyId
  handlerTy : TyId
  tableTy : TyId
  deriving Repr, DecidableEq

def integer (pr : Program) (t : TyId) : Bool :=
  match pr.tys[t]? with | some .int => true | _ => false

def nominal (l : Layout) (pr : Program) : Option Nominal := do
  guard (decide (pr.types.toList.map (·.name)).Nodup)
  let some ⟨s,.struct fs⟩ := pr.types[pr.state]? | none
  guard (s == l.frame.state.name.text &&
    fs.map (·.name) == l.frame.state.fields.map (·.name.text))
  guard (fs.zipIdx.all fun (f,i) => i == l.field || integer pr f.ty)
  let table := (← fs[l.field]?).ty
  let some (.map kt ht) := pr.tys[table]? | none
  let some (.defn k) := pr.tys[kt]? | none
  let some (.defn h) := pr.tys[ht]? | none
  let some ⟨key,.atoms names⟩ := pr.types[k]? | none
  let some ⟨handler,.struct [payload]⟩ := pr.types[h]? | none
  guard (key == l.key && names == l.labels && handler == l.handler &&
    payload.name == l.payload && integer pr payload.ty)
  return ⟨k,h,kt,ht,table⟩

/-- Resolve the invoked action by its qualified name, definition span and
    arity, independently of effect metadata discarded by the IR decoder. -/
private def actionAt (p : Packet) (owner : String) (f : _root_.Surface.FnItem)
    (id : ActionId) : Option Action := do
  let a ← p.program.actions[id]?
  guard (a.name == owner ++ "::" ++ f.name.text &&
    a.params == f.params.length + f.selfParam.isSome.toNat &&
    p.sites.actions[id]? == some ⟨0,f.span.lo,f.span.hi⟩)
  return a

private def opAt (p : Packet) (l : Layout) (op : String) (id : ActionId)
    (params : List TyId) : Option Step := do
  let [f] := l.binding.ops.filter (·.name.text == op) | none
  let a ← actionAt p l.handler f id
  guard (a.params == params.length && (a.locals.take a.params).map (·.ty) == params)
  return a.body

/-- Integer annotations alone do not exclude a handle. Inspect both leaves
    of each arithmetic/comparison node, down to the actual inputs. The
    workload can read ordinary self fields only. Operations can read their
    one payload field, plus the integer parameter in the write operation. -/
private inductive Inputs where
  | workload (layout : Layout) (state : TyId)
  | handler (ty : TyId) (writing : Bool)

private def operand (src : Inputs) (it : TyId) : SpockIR.Expr → Bool
  | .mk (.int z) t => t == it && SourceSem.inRange z
  | .mk (.field (.mk (.local_ 0) s) i) t => t == it && match src with
    | .workload l st => s == st && i != l.field && i < l.frame.state.fields.length
    | .handler ht _ => s == ht && i == 0
  | .mk (.local_ 1) t => t == it && match src with
    | .handler _ true => true
    | _ => false
  | _ => false

private def scalarInput (src : Inputs) (it : TyId) : SpockIR.Expr → Bool
  | .mk (.binary op left right) t =>
    t == it && [BinOp.add,.sub,.mul,.div,.rem].contains op &&
      operand src it left && operand src it right
  | e => operand src it e

private def condition (pr : Program) (src : Inputs) (it : TyId) (e : SpockIR.Expr) : Bool :=
  match e with
  | .mk (.binary op left right) t =>
    (match pr.tys[t]? with | some .bool => true | _ => false) &&
    [BinOp.eq,.ne,.lt,.le,.gt,.ge].contains op &&
      scalarInput src it left && scalarInput src it right
  | _ => false

private def start (p : Packet) (l : Layout) (n : Nominal) : Option TyId := do
  let .mk [.let_ _ _ (.mk (.call (.mk (.path ⟨[i,op],_⟩) _) []) _) _] _ _ :=
    l.frame.init.body | none
  guard (i.text == l.iface)
  let pr := p.program
  let a ← actionAt p l.frame.state.name.text l.frame.init pr.model.init
  let .bind h new [] (.yield (.mk (.struct sid fs) t)) := a.body | none
  let some (.defn state) := pr.tys[t]? | none
  guard (a.params == 0 && state == pr.state && sid == state &&
    fs.length == l.frame.state.fields.length)
  guard (fs.zipIdx.all fun (e,j) => j == l.field || match e with
    | .mk (.int z) ty => integer pr ty && SourceSem.inRange z
    | _ => false)
  let some (.mk (.mapOf k (.type kt) (.mk (.local_ v) ht)) mt) := fs[l.field]? | none
  guard (h != k && h == v && mt == n.tableTy && ht == n.handlerTy && kt == n.keyTy)
  let .yield (.mk (.struct d [.mk (.int z) it]) result) ← opAt p l op.text new [] | none
  guard (d == n.handlerId && result == ht && integer pr it && SourceSem.inRange z)
  return t

private def commitAt (l : Layout) (n : Nominal) (key handle v x it : Nat)
    (updates : List (List PathStep × SpockIR.Expr)) : Option Unit := do
  let indices ← updates.mapM fun (path,value) => do
    match path, value with
    | [.field i], .mk (.local_ localId) ty =>
      guard (i < l.frame.state.fields.length && i != l.field && ty == it &&
        (localId == v || localId == x))
      return i
    | [.field i,.index (.mk (.local_ j) kt)], .mk (.local_ h) ht =>
      guard (i == l.field && j == key && kt == n.keyTy && h == handle && ht == n.handlerTy)
      return i
    | _, _ => none
  guard (decide indices.Nodup && indices.contains l.field)

/-- Restrict to one keyed call with a write followed by a read. Check the
    same instance crosses both calls and returns to the original column/key.
    Scalar provenance is checked here. Full semantics still require F0020. -/
private def flow (p : Packet) (l : Layout) (n : Nominal) (st : TyId)
    (f : _root_.Surface.FnItem) (a : Action) : Option Unit := do
  let .mk [.require .., .let_ .., .let_ _ _ (.mk (.method _ w [_]) _) _,
    .let_ _ _ (.mk (.method _ r []) _) _] _ _ := f.body | none
  let .ite test (.let_ v init (.bind h put [get,.mk (.local_ val) it] rest)) .stop := a.body | none
  let .mk (.index (.mk (.field (.mk (.local_ 0) s) col) mt) (.mk (.local_ 1) kt)) ht := get
    | none
  guard (s == st && col == l.field && mt == n.tableTy && kt == n.keyTy &&
    ht == n.handlerTy && val == v && integer p.program it)
  let src := Inputs.workload l st
  guard (condition p.program src it test && scalarInput src it init)
  let .yield (.mk (.struct d [value]) out) ← opAt p l w.text put [ht,it] | none
  guard (d == n.handlerId && out == ht && scalarInput (.handler ht true) it value)
  let .bind pair read [.mk (.local_ recv) ht'] rest := rest | none
  guard (recv == h && ht' == ht)
  let .yield (.mk (.tuple [.mk (.local_ 0) receiver,answer]) ret) ← opAt p l r.text read [ht]
    | none
  guard (receiver == ht && scalarInput (.handler ht false) it answer)
  let .let_ g (.mk (.component (.mk (.local_ c) pt) 0) gt)
    (.let_ x (.mk (.component (.mk (.local_ d) pt') 1) xt)
    (.yield (.mk (.update (.mk (.local_ 0) base) updates) result))) := rest | none
  let some (.tuple ts) := p.program.tys[pt]? | none
  guard (ret == pt && c == pair && d == pair && gt == ht && xt == it && pt' == pt && ts == [ht,it] &&
    base == st && result == st && decide [0,1,v,h,pair,g,x].Nodup)
  commitAt l n 1 g v x it updates

def calls (p : Packet) (l : Layout) (n : Nominal) : Option Unit := do
  let pr := p.program
  guard (p.id.model == pr.model.name && decide (pr.actions.toList.map (·.name)).Nodup)
  let st ← start p l n
  let state := l.frame.state.name.text
  let a ← actionAt p state l.frame.next pr.model.next
  let .oneOf k (.type kt) (.bind z id [.mk (.local_ 0) s,.mk (.local_ arg) t]
    (.yield (.mk (.local_ dst) ret))) := a.body | none
  guard (a.params == 1 && k != 0 && z != 0 && z != k && arg == k && dst == z &&
    kt == n.keyTy && kt == t && s == st && ret == st)
  let [f] := l.frame.methods.filter fun m => (actionAt p state m id).isSome | none
  let .mk [] (.mk (.any [.mk (.mk (.path ⟨[binder],_⟩) _) (.type key) _]
    (.block (.mk [] (.mk (.method (.mk .selfValue _) op
      [.mk none (.mk (.path ⟨[use],_⟩) _)]) _) _))) _) _ := l.frame.next.body | none
  guard (op.text == f.name.text && binder.text == use.text && simple key == some l.key)
  let body ← actionAt p state f id
  guard (body.params == 2 && (body.locals.take 2).map (·.ty) == [st,kt])
  flow p l n st f body

end F0029.RustSearch.ReadBack
