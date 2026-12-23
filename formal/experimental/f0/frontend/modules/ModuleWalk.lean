import ModuleScope

namespace F0.Modules
open Surface

def Scope.bind (s : Scope) (name : String) : Scope := { s with locals := name :: s.locals }

def Scope.typePath (s : Scope) (p : Path) : Check Path := do
  if let [id] := p.segments then
    if ["Int","Bool","Nat","Set","Map","Seq","Temporal","Fairness","String","Char","Option"].contains id.text ||
       (id.text == "Self" && s.receiver.isSome) then return p
  s.path p [.ty]

def Scope.valuePath (s : Scope) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if s.locals.contains x.text then return p
    if ["maps","always","leads_to","ranking","weakly_fair","strongly_fair","eventually",
        "enabled","steps_to","Some","None","one_of"].contains x.text &&
        !s.visible.any (·.key == x.text) then return p
  s.path p [.const,.ctor,.fn,.spec]

def pattern (s : Scope) (p : Pattern) (binding : Bool) : Check (Pattern × Scope) := do
  let .mk k span := p
  match k with
  | .wild | .bool _ | .int _ | .bitVec _ => return (p,s)
  | .path q =>
    if let [x] := q.segments then
      if binding || (!s.visible.any (fun a => a.key == x.text && a.kind == .ctor) &&
                      x.text.toList.head?.any Char.isLower) then
        return (p, s.bind x.text)
    return (.mk (.path (← s.path q [.ctor])) span,s)
  | .or alts =>
    let ps ← alts.mapM fun
      | .mk (.path q) pos => do pure (Pattern.mk (.path (← s.path q [.ctor])) pos)
      | _ => throw "unsupported alternative"
    return (.mk (.or ps) span, s)
  | _ => throw "unsupported destructuring"

-- Carry the lexical environment explicitly through every child. Fuel bounds
-- descent through the mutually nested Surface types, never name search.
structure Walker where
  expr : Scope → Expr → Check Expr
  ty : Scope → TypeExpr → Check TypeExpr
  block : Scope → Block → Check Block

def Walker.params (w : Walker) (s : Scope) (xs : List Param) : Check (List Param × Scope) := do
  let names := xs.map fun | .mk x _ _ => x.text
  distinct names "duplicate parameter"
  let ps ← xs.mapM fun | .mk x t loc => do pure (Param.mk x (← w.ty s t) loc)
  return (ps, { s with locals := names ++ s.locals })

def Walker.binders (w : Walker) (s : Scope) (bs : List Binder) : Check (List Binder × Scope) := do
  let mut env := s
  let mut out := []
  for .mk p d loc in bs do
    let dom ← match d with
      | .type t => Domain.type <$> w.ty env t
      | .in_ e => Domain.in_ <$> w.expr env e
    let (pat, next) ← pattern env p true
    env := next
    out := Binder.mk pat dom loc :: out
  return (out.reverse, env)

def Walker.visitBlock (w : Walker) (s : Scope) : Block → Check Block
  | .mk stmts tail loc => do
    let mut env := s
    let mut out := []
    for st in stmts do
      match st with
      | .require e pos => out := Stmt.require (← w.expr env e) pos :: out
      | .let_ p t e pos =>
        let (pat,next) ← pattern env p true
        out := Stmt.let_ pat (← t.mapM (w.ty env)) (← w.expr env e) pos :: out
        env := next
      | .requireLet p e pos =>
        let (pat,next) ← pattern env p false
        out := Stmt.requireLet pat (← w.expr env e) pos :: out
        env := next
    return .mk out.reverse (← w.expr env tail) loc

def Walker.visitType (w : Walker) (s : Scope) : TypeExpr → Check TypeExpr
  | .mk k loc => do
    let ty := w.ty s
    let kind ← match k with
      | .path p ts => do pure (TypeExprKind.path (← s.typePath p) (← ts.mapM ty))
      | .range a b i => do pure (.range (← w.expr s a) (← w.expr s b) i)
      | .tuple xs => .tuple <$> xs.mapM ty
      | .fnType xs t => do pure (.fnType (← xs.mapM ty) (← ty t))
      | .anyTrait .. => throw "trait type"
    return .mk kind loc

def Walker.kind (w : Walker) (s : Scope) (k : ExprKind) : Check ExprKind := do
  let ev := w.expr s
  let args := fun (xs : List Arg) => xs.mapM fun | .mk i e => Arg.mk i <$> ev e
  match k with
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ => return k
  | .selfValue => require (s.locals.contains "self") "unbound self"; return k
  | .path p => return .path (← s.valuePath p)
  | .tuple xs => return .tuple (← xs.mapM ev)
  | .seq xs => return .seq (← xs.mapM ev)
  | .set xs => return .set (← xs.mapM ev)
  | .map xs => return .map (← xs.mapM fun (a,b) => do pure (← ev a, ← ev b))
  | .setOf v bs f | .seqOf v bs f =>
    let (binds,env) ← w.binders s bs
    let value ← w.expr env v
    let pred ← f.mapM (w.expr env)
    return match k with
      | .setOf .. => .setOf value binds pred
      | _ => .seqOf value binds pred
  | .mapOf a b bs =>
    let (binds,env) ← w.binders s bs
    return .mapOf (← w.expr env a) (← w.expr env b) binds
  | .struct p ts fields base =>
    let fs ← fields.mapM fun (id, rhs) => do
      let value := rhs.getD (.mk (.path ⟨[id],id.span⟩) id.span)
      pure (id, some (← ev value))
    return .struct (← s.typePath p) (← ts.mapM (w.ty s)) fs (← base.mapM ev)
  | .call f xs => return .call (← ev f) (← args xs)
  | .method r m xs =>
    if let .mk .selfValue _ := r then
      require (s.receiver.any fun owner => s.members.contains (owner,m.text)) ("unknown method " ++ m.text)
    return .method (← ev r) m (← args xs)
  | .field b i =>
    if let .mk .selfValue _ := b then
      require (s.unit.file.ast.items.any fun
        | .struct st => s.unit.symbols.any (fun a => a.key == st.name.text && s.receiver == some a.target)
            && st.fields.any (·.name.text == i.text)
        | _ => false) ("unknown field " ++ i.text)
    return .field (← ev b) i
  | .component b i pos => return .component (← ev b) i pos
  | .index a b => return .index (← ev a) (← ev b)
  | .unary op a => return .unary op (← ev a)
  | .binary op a b => return .binary op (← ev a) (← ev b)
  | .range a b i => return .range (← ev a) (← ev b) i
  | .if_ c t f => return .if_ (← ev c) (← w.block s t) (← f.mapM ev)
  | .match_ a arms =>
    let ys ← arms.mapM fun | .mk p b pos => do
      let (pat,env) ← pattern s p false
      pure (Arm.mk pat (← w.expr env b) pos)
    return .match_ (← ev a) ys
  | .block b => return .block (← w.block s b)
  | .quant q bs b =>
    let (binds,env) ← w.binders s bs
    return .quant q binds (← w.block env b)
  | .any bs b =>
    let (binds,env) ← w.binders s bs
    match b with
    | .arms xs => return .any binds (.arms (← xs.mapM (w.expr env)))
    | .block body => return .any binds (.block (← w.block env body))
  | .closure ps b =>
    let (params,env) ← w.params s ps
    return .closure params (← w.expr env b)
  | .genericPath .. | .hole | .guardedMatch .. | .try_ _ | .within .. | .random .. | .lambda .. =>
    throw "unsupported expression"

def walker : Nat → Walker
  | 0 => ⟨fun _ _ => throw "depth", fun _ _ => throw "depth", fun _ _ => throw "depth"⟩
  | n+1 =>
    let w := walker n
    ⟨fun s => fun | .mk k pos => (fun k' => .mk k' pos) <$> w.kind s k,
     w.visitType, w.visitBlock⟩

def walk := walker 256

end F0.Modules
