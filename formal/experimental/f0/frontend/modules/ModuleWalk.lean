import ModuleScope

namespace F0.Modules
open Surface

def Scope.expecting (s : Scope) (h : Hint) : Scope := { s with expected := h }

def Scope.bind (s : Scope) (name : String) (h : Hint := .unknown) : Scope :=
  { s with locals := name :: s.locals, localTypes := (name,h) :: s.localTypes }

def Scope.infer (s : Scope) : Expr → Hint
  | .mk (.block (.mk [] tail _)) _ => s.infer tail
  | .mk .selfValue _ => (s.receiver.map Hint.named).getD .unknown
  | .mk (.path ⟨[x],_⟩) _ =>
    ((s.localTypes.lookup x.text).orElse fun _ => s.types.consts.lookup x.text).getD .unknown
  | .mk (.field b x) _ => s.types.field (s.infer b) x.text
  | .mk (.index b _) _ => (s.infer b).arg? "Map"
  | .mk (.struct ⟨[x],_⟩ ..) _ =>
    if x.text == "Self" then (s.receiver.map Hint.named).getD .unknown else .named x.text
  | _ => .unknown

def Scope.expectedCtor (s : Scope) (p : Path) : Option Path := do
  let [x] := p.segments | none
  let owner ← s.types.canonical s.expected
  let sym ← s.types.constructors.find? fun a => a.owner == some owner && a.key == x.text
  return ⟨[{ x with text := sym.target }],p.span⟩

/-- The engine picks a bare constructor by the type its position expects. The
hints follow that type only in part, so a name shared by several types needs
a hint. Without one the visible constructor may belong to the wrong type. A
rival declaration of that name is refused, since the engine may prefer it. -/
def Scope.bareCtor (s : Scope) (p : Path) (rivals : List Kind := [.const,.fn]) :
    Check (Option Path) := do
  let [x] := p.segments | return none
  let ctors := s.types.constructors.filter (·.key == x.text)
  if ctors.isEmpty then return none
  require (!s.visible.any fun a => a.key == x.text && rivals.contains a.kind)
    ("ambiguous name " ++ x.text)
  if let some q := s.expectedCtor p then return some q
  require (ctors.length == 1) ("ambiguous constructor " ++ x.text)
  return none

def Scope.typePath (s : Scope) (p : Path) : Check Path := do
  if let [id] := p.segments then
    if id.text == "Self" then
      require s.receiver.isSome "unbound Self"
      s.ownSelf
      return p
    if ["Int","Bool","Nat","Set","Map","Seq","Temporal","Fairness","String","Char","Option"].contains id.text then
      return p
  s.path p [.ty]

def Scope.valuePath (s : Scope) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if s.locals.contains x.text then return p
    if let some q ← s.bareCtor p then return q
    if ["maps","always","leads_to","ranking","weakly_fair","strongly_fair","eventually",
        "enabled","steps_to","Some","None","one_of"].contains x.text &&
        !s.visible.any (·.key == x.text) then return p
  s.path p [.const,.ctor,.fn,.spec]

private def ctorPath (s : Scope) (p : Path) : Check Path := do
  if let some q ← s.bareCtor p then return q
  s.path p [.ctor]

/-- Whether the linked file has a constructor of this name under another one. -/
def Scope.renamedCtor (s : Scope) (x : String) : Bool :=
  s.types.constructors.any fun c => c.key == x && c.target != x

/-- On a value that is no variant, a bare name in an arm is a new variable, whatever constructors there are. So a
renamed constructor needs a variant that has it. Where the type is not known, only an uppercase name that hides no
local is let through. The loader refuses that one if it is no constructor of the type. -/
private def armCtor (s : Scope) (p : Path) : Check Path := do
  if let [x] := p.segments then
    require (!s.renamedCtor x.text || (s.expectedCtor p).isSome ||
      (x.text.toList.head?.any Char.isUpper && !s.locals.contains x.text)) ("ambiguous pattern " ++ x.text)
  ctorPath s p

/-- A name that stays as written becomes a variable. In Spock it can be a constructor, if the value is a variant. -/
private def newVariable (s : Scope) (x : String) (ty : Hint) : Check Unit :=
  require (!s.renamedCtor x || (s.types.canonical ty).any fun t =>
    !s.types.constructors.any (·.owner == some t)) ("ambiguous name " ++ x)

def pattern (s : Scope) (p : Pattern) (binding : Bool) : Check (Pattern × Scope) := do
  let .mk k span := p
  match k with
  | .wild | .bool _ | .int _ | .bitVec _ => return (p,s)
  | .path q =>
    if let [x] := q.segments then
      if !binding && x.text == "None" then
        let .app "Option" _ := s.expected | throw "expected Option"
        return (p,s)
      if binding || (!s.types.constructors.any (·.key == x.text) &&
          x.text.toList.head?.any Char.isLower) then
        return (p, s.bind x.text s.expected)
    return (.mk (.path (← armCtor s q)) span,s)
  | .or alts =>
    let ps ← alts.mapM fun
      | .mk (.path q) pos => do pure (Pattern.mk (.path (← armCtor s q)) pos)
      | _ => throw "unsupported alternative"
    return (.mk (.or ps) span, s)
  | .positional ⟨[x],_⟩ [.mk (.path ⟨[v],_⟩) _] =>
    let .app "Option" ty := s.expected | throw "expected Option"
    require (x.text == "Some" && v.text.toList.head?.any Char.isLower) "expected Some binding"
    newVariable s v.text ty
    return (p, s.bind v.text ty)
  | .named q fs rest =>
    let path ← ctorPath s q
    let [owner] := path.segments | throw "unsupported qualified pattern"
    distinct (fs.map (·.1.text)) "duplicate pattern field"
    let mut env := s
    for (id,sub) in fs do
      require sub.isNone "nested pattern"
      let some (_,_,ty) := s.types.fields.find? fun (n,k,_) => n == owner.text && k == id.text
        | throw "unknown pattern field"
      newVariable s id.text ty
      env := env.bind id.text ty
    return (.mk (.named path fs rest) span, env)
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
  return (ps, ps.foldl (fun env (.mk x t _) => env.bind x.text (hint t)) s)

def Walker.binders (w : Walker) (s : Scope) (bs : List Binder) : Check (List Binder × Scope) := do
  let mut env := s
  let mut out := []
  for .mk p d loc in bs do
    let dom ← match d with
      | .type t => Domain.type <$> w.ty env t
      | .in_ e => Domain.in_ <$> w.expr env e
    let ty := match dom with
      | .type t => hint t
      | .in_ e => (env.infer e).arg? "Set"
    let (pat, next) ← pattern (env.expecting ty) p true
    env := next.expecting s.expected
    out := Binder.mk pat dom loc :: out
  return (out.reverse, env)

def Walker.visitBlock (w : Walker) (s : Scope) : Block → Check Block
  | .mk stmts tail loc => do
    let mut env := s.expecting .unknown
    let mut out := []
    for st in stmts do
      match st with
      | .require e pos => out := Stmt.require (← w.expr env e) pos :: out
      | .let_ p t e pos =>
        let ty ← t.mapM (w.ty env)
        let rhs ← w.expr (env.expecting ((ty.map hint).getD .unknown)) e
        let (pat,next) ← pattern (env.expecting ((ty.map hint).getD (env.infer rhs))) p true
        out := Stmt.let_ pat ty rhs pos :: out
        env := next.expecting .unknown
      | .requireLet p e pos =>
        let (pat,next) ← pattern env p false
        out := Stmt.requireLet pat (← w.expr env e) pos :: out
        env := next
    return .mk out.reverse (← w.expr (env.expecting s.expected) tail) loc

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
  let plain := s.expecting .unknown
  let ev := w.expr plain
  let args := fun (xs : List Arg) => xs.mapM fun | .mk i e => Arg.mk i <$> ev e
  match k with
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ => return k
  | .selfValue => require (s.locals.contains "self") "unbound self"; return k
  | .path p => return .path (← s.valuePath p)
  | .tuple xs => return .tuple (← xs.mapM ev)
  | .seq xs => return .seq (← xs.mapM ev)
  | .set xs => return .set (← xs.mapM (w.expr (s.expecting (s.expected.arg? "Set"))))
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
    return .mapOf (← w.expr (env.expecting .unknown) a)
      (← w.expr (env.expecting (s.expected.arg? "Map")) b) binds
  | .struct p ts fields base =>
    let path ← match p.segments with
      | [x] => if x.text == "Self" then s.typePath p else
          if let some q ← s.bareCtor p [.ty] then pure q else s.path p [.ty,.ctor]
      | _ => s.path p [.ty,.ctor]
    let owner := match path.segments.getLast? with
      | some x => if x.text == "Self" then (s.receiver.map Hint.named).getD .unknown else .named x.text
      | none => Hint.unknown
    let fs ← fields.mapM fun (id, rhs) => do
      let value := rhs.getD (.mk (.path ⟨[id],id.span⟩) id.span)
      pure (id, some (← w.expr (s.expecting (s.types.field owner id.text)) value))
    return .struct path (← ts.mapM (w.ty s)) fs (← base.mapM ev)
  | .call f xs =>
    if let .mk (.path ⟨[x],_⟩) _ := f then
      s.callee x.text
      if x.text == "Some" && !s.locals.contains x.text && !s.visible.any (·.key == x.text) then
        let [.mk id arg] := xs | throw "Some arity"
        return .call f [.mk id (← w.expr (s.expecting (s.expected.arg? "Option")) arg)]
    return .call (← w.expr s f) (← args xs)
  | .method r m xs =>
    if let .mk .selfValue _ := r then
      require (s.receiver.any fun owner => s.members.contains (owner,m.text)) ("unknown method " ++ m.text)
    let recv ← ev r
    if m.text == "update" then
      if let [.mk i key,.mk j value] := xs then
        let ty := (s.infer recv).arg? "Map"
        return .method recv m [.mk i (← ev key),.mk j (← w.expr (s.expecting ty) value)]
    return .method recv m (← args xs)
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
  | .binary op a b =>
    let lhs ← ev a
    let ty := match op with
      | .eq | .ne => s.infer lhs
      | .in_ => .app "Set" (s.infer lhs)
      | _ => .unknown
    return .binary op lhs (← w.expr (s.expecting ty) b)
  | .range a b i => return .range (← ev a) (← ev b) i
  | .if_ c t f =>
    let other ← f.mapM (w.expr s)
    let branch := match s.expected, other with
      | .unknown, some rhs => s.expecting (s.infer rhs)
      | _, _ => s
    return .if_ (← ev c) (← w.block branch t) other
  | .match_ a arms =>
    let scrutinee ← ev a
    let ys ← arms.mapM fun | .mk p b pos => do
      let (pat,env) ← pattern (s.expecting (s.infer scrutinee)) p false
      pure (Arm.mk pat (← w.expr (env.expecting s.expected) b) pos)
    return .match_ scrutinee ys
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
