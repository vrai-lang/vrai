import ModuleScope

namespace F0.Modules
open Surface

def Scope.expecting (s : Scope) (h : Hint) : Scope := { s with expected := h }

def Scope.bind (s : Scope) (name : String) (h : Hint := .unknown) : Scope :=
  { s with locals := name :: s.locals, localTypes := (name,h) :: s.localTypes }

/-- What is known of a local that is a function. No type has this name. -/
def functionHint : Hint := .app "fn" .unknown

/-- The hint for a parameter of this type, given the hint of the type. -/
def paramHint : TypeExpr → Hint → Hint
  | .mk (.fnType ..) _, _ => functionHint
  | _, h => h

def Scope.infer (s : Scope) : Expr → Hint
  | .mk (.block (.mk [] tail _)) _ => s.infer tail
  | .mk .selfValue _ => (s.receiver.map Hint.named).getD .unknown
  | .mk (.path ⟨[x],_⟩) _ =>
    ((s.localTypes.lookup x.text).orElse fun _ => s.types.consts.lookup x.text).getD .unknown
  | .mk (.field b x) _ => s.types.field (s.infer b) x.text
  | .mk (.index b _) _ => (s.infer b).arg? "Map"
  | .mk (.struct ⟨[x],_⟩ ..) _ =>
    if x.text == "Self" then (s.receiver.map Hint.named).getD .unknown else .named x.text
  | .mk (.closure ..) _ => functionHint
  | _ => .unknown

/-! ## Imported names

An import can give a declaration another name. Spock's `resolve_path` takes that name back to the
declared one first. Only then does `resolve_ctor` look for a constructor, in the expected type and
then in the declaring file. Every linker does the same with the definitions below. -/

/-- The name of an opened symbol in the file that declares it. -/
def Edge.declared (e : Edge) (a : Symbol) : String :=
  ((e.dest.symbols.find? (·.target == a.target)).map (·.key)).getD a.key

/-- What an item import binds a bare name to, with its declared name. -/
def Scope.import? (s : Scope) (x : String) : Option (Symbol × String) :=
  s.imports.findSome? fun e => (e.opened.find? (·.key == x)).map fun a => (a, e.declared a)

def Scope.declared (s : Scope) (x : String) : String := ((s.import? x).map (·.2)).getD x

/-- Whether a bare name could be a constructor of some type. In a pattern such a name is never
taken for a new variable. The name as written counts too, since the linked file can still have it. -/
def Scope.isCtor (s : Scope) (x : String) : Bool :=
  let name := s.declared x
  s.types.constructors.any fun a => a.key == name || a.key == x

def Scope.expectedCtor (s : Scope) (p : Path) : Option Path := do
  let [x] := p.segments | none
  let owner ← s.types.canonical s.expected
  let name := s.declared x.text
  let sym ← s.types.constructors.find? fun a => a.owner == some owner && a.key == name
  return ⟨[{ x with text := sym.target }],p.span⟩

/-! ## Names that Spock reads itself

Every linker asks these definitions which names are not a declaration's. They follow
`ty_inner`, `path_call` and `resolve_ctor` in `spock_types/src/lower.rs`. A linker renames
what it resolves, so a built-in name that it takes for a declaration has another meaning
in every later step, and no later check on built-in names can see it. -/

/-- No file can declare these types. -/
def closedTypes : List String :=
  ["Int","Bool","Nat","Set","Map","Seq","Temporal","Fairness","Option"]

/-- A file can declare a type of this name, for its constructors, but the bare name in a
type position there still means the integer. -/
def widthTypes : List String := ["u8","u16","u32","u64","i8","i16","i32","i64"]

/-- A file's own type of this name hides the built-in one. -/
def openTypes : List String := ["String","Char","Rational","Result","f8","f16","f32","f64"]

/-- Whether a type is known to have no functions as values. An import can give a type without a
definition any type, also a function type, so such a type is not known. -/
def Types.isData (ts : Types) (h : Hint) : Bool := match h with
  | .app x _ => closedTypes.contains x
  | _ => (ts.canonical h).any fun x => closedTypes.contains x || widthTypes.contains x ||
    ts.constructors.any (·.owner == some x) || ts.fields.any (·.1 == x)

/-- Whether an item import binds the name in this file. -/
def Scope.imported (s : Scope) (x : String) : Bool := s.imports.any (·.opened.any (·.key == x))

/-- The scope in which a callee is read. Spock calls a local only if it is a function. Any other local
does not hide the declaration, as in `g(g)`. An imported declaration, and every one in an imported file,
has another name than the one written. Then a local of a type that is not known could be either, so it is
refused. Left as written, the callee could also become a built-in one, such as `Ok`. -/
def Scope.calling (s : Scope) : Expr → Check Scope
  | .mk (.path ⟨[x],_⟩) _ => do
    if !s.locals.contains x.text then return s
    let ty := (s.localTypes.lookup x.text).getD .unknown
    if let .app "fn" _ := ty then return s
    if s.types.isData ty then return { s with locals := s.locals.filter (· != x.text) }
    require (!s.imported x.text && s.unit.symbols.all fun a => a.target == a.key) ("ambiguous callee " ++ x.text)
    return s
  | _ => return s

def Scope.ownType (s : Scope) (x : String) : Bool :=
  s.unit.symbols.any fun a => a.key == x && a.kind == .ty

/-- Whether a bare name in a type position is a built-in type. An import of the name comes
before all of them, and a type of this file only before the open ones. -/
def Scope.builtinType (s : Scope) (x : String) : Bool :=
  !s.imported x && (closedTypes.contains x || widthTypes.contains x ||
    (openTypes.contains x && !s.ownType x))

/-- The names in the linked file of all types that the files declare. -/
def typeNames (all : List Scope) : List String :=
  all.flatMap fun s => (s.unit.symbols.filter (·.kind == .ty)).map (·.target)

/-- A name that stays as written is read among the entry's declarations, which keep their names. -/
def Scope.noEntryType (s : Scope) (x : String) : Check Unit :=
  require (!s.types.names.contains x) ("ambiguous type " ++ x)

/-- `builtinType`, for a name that stays as written. The linked file reads such a name among
the entry's declarations, which keep their names. So a built-in type of an imported file is
refused if the entry has a type of that name. -/
def Scope.keepsType (s : Scope) (x : String) : Check Bool := do
  if !s.builtinType x then return false
  if openTypes.contains x then s.noEntryType x
  return true

/-- The constructors of `Option`. A variant can declare them too. Bare, they never mean the
constructor that is in sight: `Some(x)` is an `Option`, and elsewhere the expected type decides. -/
def optionCtor (x : String) : Bool := x == "Some" || x == "None"

/-- `Some` and `None` are read by how they are written, here and in every later step. An import that
renames something to or from one of them is refused. -/
def Scope.plainOptions (s : Scope) : Check Unit :=
  require (s.imports.all fun e => e.opened.all fun a =>
    a.key == e.declared a || !(optionCtor a.key || optionCtor (e.declared a))) "renamed Option constructor"

/-- Whether a constant or a function in sight has this name, by `kinds`. The two wider tests come first
and decide most names. A proof about every list of atoms can settle those and not the last one, see
`no_rival` in `../v11_family/FamilyRead.lean`. -/
def Scope.hides (s : Scope) (x : String) (kinds : List Kind) : Bool :=
  s.visible.any (·.key == x) &&
    s.visible.any (fun a => a.key == x && [Kind.const,.fn].contains a.kind) &&
    s.visible.any (fun a => a.key == x && kinds.contains a.kind)

/-- Callees that Spock knows by their text, whatever the file declares or imports. -/
def textCallees : List String :=
  ["Some","maps","enabled","steps_to","one_of","always","eventually","leads_to",
   "weakly_fair","strongly_fair"]

/-- Whether a callee keeps its text. Spock looks at a constant that holds a function first, and
at a function `Some` where an `Option` is expected. Neither is read here, so both are refused. -/
def Scope.textCallee (s : Scope) : Expr → Check Bool
  | .mk (.path ⟨[x],_⟩) _ => do
    if !textCallees.contains x.text then return false
    require (!s.hides x.text (if x.text == "Some" then [.const,.fn] else [.const])) ("ambiguous name " ++ x.text)
    return true
  | .mk (.path ⟨[owner,x],_⟩) _ => do
    if !(owner.text == "Option" && x.text == "Some") then return false
    require (!s.imports.any (·.alias == some "Option")) "ambiguous name Option::Some"
    return true
  | _ => return false

/-- The engine picks a bare constructor by the type its position expects. The
hints follow that type only in part, so a name shared by several types needs
a hint. Without one the visible constructor may belong to the wrong type. A
rival declaration of that name is refused, since the engine may prefer it. -/
def Scope.bareCtor (s : Scope) (p : Path) (rivals : List Kind := [.const,.fn]) :
    Check (Option Path) := do
  let [x] := p.segments | return none
  let name := s.declared x.text
  let ctors := s.types.constructors.filter (·.key == name)
  if ctors.isEmpty then
    require (name == x.text || !s.isCtor x.text) ("ambiguous name " ++ x.text)
    return none
  require ((s.import? x.text).all (·.1.kind == .ctor)) ("ambiguous name " ++ x.text)
  require (!s.visible.any fun a => a.key == x.text && rivals.contains a.kind)
    ("ambiguous name " ++ x.text)
  if optionCtor x.text then
    -- The variant's own one is left to the v1.1 linkers, which know the type of the position.
    let .app "Option" _ := s.expected | throw ("ambiguous constructor " ++ x.text)
    return some p
  if let some q := s.expectedCtor p then return some q
  require (ctors.length == 1) ("ambiguous constructor " ++ x.text)
  return none

def Scope.typePath (s : Scope) (p : Path) : Check Path := do
  if let [id] := p.segments then
    -- Standing alone, `Self` is the type of the `impl` and never a `type Self` of this file. An imported one
    -- comes before both, and later steps would read the name as the `impl`'s, so it is refused.
    if id.text == "Self" then
      require s.receiver.isSome "unbound Self"
      require (!s.imported id.text) "ambiguous type Self"
      return p
    if ← s.keepsType id.text then
      -- The types that the v1.0 grammar names. The others are left to the v1.1 linkers.
      require (closedTypes.contains id.text || id.text == "String" || id.text == "Char")
        ("unsupported type " ++ id.text)
      return p
  s.path p [.ty]

def Scope.valuePath (s : Scope) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if s.locals.contains x.text then return p
    if let some q ← s.bareCtor p then return q
    require (!optionCtor x.text || !s.hides x.text [.fn]) ("ambiguous name " ++ x.text)
    if ["maps","always","leads_to","ranking","weakly_fair","strongly_fair","eventually",
        "enabled","steps_to","Some","None","one_of"].contains x.text &&
        !s.visible.any (·.key == x.text) then return p
  s.path p [.const,.ctor,.fn,.spec]

private def ctorPath (s : Scope) (p : Path) : Check Path := do
  if let some q ← s.bareCtor p then return q
  s.path p [.ctor]

def pattern (s : Scope) (p : Pattern) (binding : Bool) : Check (Pattern × Scope) := do
  let .mk k span := p
  match k with
  | .wild | .bool _ | .int _ | .bitVec _ => return (p,s)
  | .path q =>
    if let [x] := q.segments then
      if !binding && x.text == "None" then
        let .app "Option" _ := s.expected | throw "expected Option"
        return (p,s)
      if binding || (!s.isCtor x.text && x.text.toList.head?.any Char.isLower) then
        return (p, s.bind x.text s.expected)
    return (.mk (.path (← ctorPath s q)) span,s)
  | .or alts =>
    let ps ← alts.mapM fun
      | .mk (.path q) pos => do pure (Pattern.mk (.path (← ctorPath s q)) pos)
      | _ => throw "unsupported alternative"
    return (.mk (.or ps) span, s)
  | .positional ⟨[x],_⟩ [.mk (.path ⟨[v],_⟩) _] =>
    let .app "Option" ty := s.expected | throw "expected Option"
    require (x.text == "Some" && v.text.toList.head?.any Char.isLower) "expected Some binding"
    return (p, s.bind v.text ty)
  | .named q fs rest =>
    let path ← ctorPath s q
    let [owner] := path.segments | throw "unsupported qualified pattern"
    distinct (fs.map (·.1.text)) "duplicate pattern field"
    let mut env := s
    for (id,sub) in fs do
      require sub.isNone "nested pattern"
      -- The shorthand is a pattern of that name, which can be a constructor.
      require (!s.isCtor id.text) ("ambiguous name " ++ id.text)
      let some (_,_,ty) := s.types.fields.find? fun (n,k,_) => n == owner.text && k == id.text
        | throw "unknown pattern field"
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
  return (ps, ps.foldl (fun env (.mk x t _) => env.bind x.text (paramHint t (hint t))) s)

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
    if ← s.textCallee f then
      if let .mk (.path ⟨[x],_⟩) _ := f then
        if x.text == "Some" && !s.locals.contains x.text then
          let [.mk id arg] := xs | throw "Some arity"
          return .call f [.mk id (← w.expr (s.expecting (s.expected.arg? "Option")) arg)]
      return .call f (← args xs)
    return .call (← w.expr (← s.calling f) f) (← args xs)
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
