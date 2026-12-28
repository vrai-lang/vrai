import V11Compose

/-!
# One file for effects and generic functions with imports

`V11Specialize` and `V11Handle` read one file and a model without a base. The linkers read several files, but
neither effects nor generic functions. `flatten` stands before all of them: it gives one file that says what the
several files say, with every name resolved where it was written.

- A declaration of module `a::b` gets the name `a::b::x`, as one identifier. No source can write that. The
  entry keeps its names. So two units never share a declaration, and two effects or two handlers never merge.
- Every path is resolved in the scope of its own file, with the locals around it. `Link.scopes` gives the scopes:
  imports, aliases, givens and cycles have the rules they have for every other source. What does not resolve is
  refused, and so is a name with more than one meaning.
- `use unit { const N = e; }` makes `e` the value of `unit::N`, resolved where the `use` stands. A constant with a
  value, given or its own, is an entry of the model behind those that the model writes.
- A model has the entries of its base with its own in their places, as `merge_models` has them. Each binding of an
  effect is an entry of its own, so `type Net = Fifo;` replaces the inherited binding of `Net` and no other.

Nothing else changes: no expression is evaluated, and no span moves. `Flat` says for each declaration and each
entry which file and which place it comes from, so an occurrence of the source is a file, a place and a span.

- One struct may handle two effects. Then the model has one copy of the struct for each of them, with the `impl` of
  that effect alone. Local effects can share the same implementation if their operations agree.
  So an operation is found by its effect, its handler and its name, and an instance of one
  effect is never one of the other. The state of a handler has the same fields in each copy, and nothing outside a
  handler can tell the copies apart, because nothing outside may name one.

A source with one file, no base and no such handler stays as it is, and so does one that the linkers read.
-/

namespace F0.V11.Import
open Surface
open F0.Modules (Scope Symbol Kind UnitInfo Edge moduleParts)
open F0.Canonical (Coverage)
open F0.V11.Handle (texts)
open F0.V11.Compose (SafeQ ViolationQ SilentQ Failed)

abbrev Check := Except String

def ensure (ok : Bool) (why : String) : Check Unit := if ok then .ok () else .error why

/-! ## When there is something to do -/

def based : Item → Bool
  | .model x => x.base.isSome
  | _ => false

/-- Two bindings of one model give the same handler, as written. -/
def shares : Item → Bool
  | .model x => !F0.V11.distinct ((x.entries.filterMap (·.handler?)).map (·.2.text))
  | _ => false

/-- The ordinary module linker requires a type declaration in the file of each impl. -/
private def needsIntOwner (f : SourceFile) : Bool :=
  (f.ast.items.any fun | .impl i => i.ty.text == "Int" && !i.items.isEmpty | _ => false) &&
    !f.ast.items.any fun
      | .type t => t.name.text == "Int"
      | .struct s => s.name.text == "Int"
      | _ => false

/-- Several files with an effect, a generic function, a callback or an impl on Int,
or an effect in a model that has a base or gives one handler to two effects. -/
def needed (g : Graph) : Bool :=
  let effects := !Compose.handlerFree g
  (Nat.blt 1 g.files.length && (effects || !g.files.all Specialize.plainFile || g.files.any needsIntOwner)) ||
    (effects && g.files.any (·.ast.items.any fun i => based i || shares i))

/-! ## Places in the source -/

/-- A declaration: the file, and its place there. -/
structure Place where
  file : String
  index : Nat
  deriving DecidableEq, Repr

/-- Where an entry of the flat model comes from. -/
inductive Origin where
  /-- An entry of a model, at its place there. It is the model itself, or one of its bases. -/
  | entry (file model : String) (position : Nat)
  /-- The value in a declaration `const N: T = e;`. -/
  | value (at_ : Place)
  /-- What a `use` gives, at its place in the list of that `use`. -/
  | given (at_ : Place) (position : Nat)
  deriving DecidableEq, Repr

/-- One copy of a handler: the effect that it is for, the handler of the source and the name of the copy. -/
structure Copy where
  effect : String
  handler : String
  name : String
  deriving DecidableEq, Repr

/-! ## Names -/

/-- What a file sees, with the locals around an expression. -/
structure Env where
  scope : Scope
  /-- The name in the flat file for each target of the linker. -/
  names : List (String × String)
  /-- Every name that some unit declares. -/
  keys : List String
  /-- The targets of the effects and the other traits. -/
  traits : List String
  /-- The name in the flat file of every type. -/
  types : List String
  /-- Every constructor of every unit. -/
  ctors : List Symbol
  /-- Operations and methods, by the target of the effect or the type. -/
  members : List (String × String)
  /-- An alias of a name, by target. -/
  aliases : List (String × String)
  locals : List String := []
  /-- The locals that a parameter's type says are functions. -/
  functions : List String := []
  /-- The type parameters around. -/
  params : List String := []
  /-- The type that `Self` is, in an `impl`. In an effect it is no type. -/
  receiver : Option String := none
  inTrait : Bool := false

def Env.bind (s : Env) (xs : List String) : Env :=
  { s with locals := xs ++ s.locals, functions := s.functions.filter (!xs.contains ·) }

/-- Whether a bare name could be a constructor of some unit, as `F0.Modules.Scope.isCtor` has it. -/
def Env.isCtor (s : Env) (x : String) : Bool :=
  let name := s.scope.declared x
  s.ctors.any fun c => c.key == name || c.key == x

def Env.flat (s : Env) (target : String) : Check String := match s.names.lookup target with
  | some x => .ok x
  | none => .error ("no name for " ++ target)

/-- The type that a name is, through its aliases. -/
def Env.owner (s : Env) : Nat → String → String
  | 0, x => x
  | n + 1, x => match s.aliases.lookup x with
    | some y => s.owner n y
    | none => x

/-- What stands behind the name of a type or an effect: an operation or a method, which keeps its name, or a
constructor of the type. An alias has only the constructors, see `F0.Modules.Scope.throughAlias`. `calls` says
that a function could stand here. -/
def Env.member (s : Env) (target : String) (m : Ident) (calls : Bool) : Check Ident := do
  let owner := s.owner (s.aliases.length + 1) target
  if owner == target && s.members.contains (owner, m.text) then return m
  let some c := s.ctors.find? (fun c => c.owner == some owner && c.key == m.text)
    | throw ("unresolved member " ++ m.text)
  -- The scope is that of a stub, which has no members.
  ensure (!calls || owner == target || !s.members.contains (owner, c.target)) ("ambiguous member " ++ m.text)
  return { m with text := ← s.flat c.target }

def Env.isTrait (s : Env) (target : String) : Bool := s.traits.contains target

/-- A path to a declaration, resolved where it is written. -/
def Env.path (s : Env) (ok : Symbol → Bool) (p : Path) : Check Path := do
  let (sym, id, tail) ← Link.symbol s.scope p
  let x := { id with text := ← s.flat sym.target }
  match tail with
  | [] => do
    ensure (ok sym) ("wrong declaration kind " ++ id.text)
    return ⟨[x], p.span⟩
  | [m] => do
    ensure (sym.kind == .ty) "invalid owner"
    return ⟨[x, ← s.member sym.target m (ok { sym with kind := .fn })], p.span⟩
  | _ => throw "invisible qualified name"

/-- Whether a type name stays as written because it is built in. The linked file reads it among the
entry's declarations, which keep their names, so it is refused if the entry has a type of that name. A
function, a constant or a constructor of that name in this file hides no type. -/
def Env.keepsType (s : Env) (x : String) : Check Bool := do
  if !(← s.scope.keepsType x) then return false
  ensure (!F0.Modules.openTypes.contains x || !s.types.contains x) ("ambiguous type " ++ x)
  return true

/-- Whether the name before a member is built in. No declaration or import of the file has it. There a type of
the entry comes before every built-in one, also before an integer type, which is built in as a type. -/
def Env.keepsOwner (s : Env) (x : String) : Check Bool := do
  if !builtinTypes.contains x || s.scope.ownType x || s.scope.imports.any (·.alias == some x) then return false
  if !(← s.keepsType x) then return false
  ensure (!s.types.contains x) ("ambiguous type " ++ x)
  return true

/-- Built-in names of values that no unit declares and no import of this file gives to something else. -/
def Env.builtin (s : Env) (xs : List String) (x : String) : Bool :=
  xs.contains x && !s.keys.contains x && !s.scope.imported x

def values : List String := "ranking" :: "when" :: builtinNames

def Env.type (s : Env) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if s.params.contains x.text then return p
    if x.text == "Self" then
      ensure (s.receiver.isSome || s.inTrait) "unbound Self"
      ensure (!s.scope.imported x.text) "ambiguous type Self"
      return p
    if ← s.keepsType x.text then return p
  s.path (fun a => a.kind == .ty && !s.isTrait a.target) p

def Env.trait (s : Env) (p : Path) : Check Path := s.path (fun a => a.kind == .ty && s.isTrait a.target) p

/-- Without an expected type, a bare constructor has to be unique across units and visible here. -/
def Env.ctor? (s : Env) (x : Ident) : Check (Option Ident) := do
  let name := s.scope.declared x.text
  let [] := s.ctors.filter (·.key == name) | do
    let [c] := s.ctors.filter (·.key == name) | throw ("ambiguous constructor " ++ x.text)
    let some a := Link.find s.scope.visible x.text | throw ("constructor out of sight " ++ x.text)
    ensure (a.kind == .ctor && a.target == c.target) ("ambiguous name " ++ x.text)
    return some { x with text := ← s.flat c.target }
  ensure (!s.isCtor x.text) ("ambiguous name " ++ x.text)
  return none

/-- Spock calls a local only if it is a function. Any other local does not hide the declaration, as in
`g(g)`. The flat file reads the bare name there as the entry's, or as a built-in one such as `Ok`. So the
declaration meant here has to have that name in the flat file, and without one no file may have it. -/
def Env.callable (s : Env) (p : Path) : Check Unit := do
  let [x] := p.segments | return
  if !s.locals.contains x.text || s.functions.contains x.text then return
  let same := match Link.find s.scope.visible x.text with
    | some a => s.names.lookup a.target == some x.text
    | none => !s.names.any (·.2 == x.text)
  ensure same ("ambiguous callee " ++ x.text)

/-- A value, or a type in front of a member. A pattern has no `calls`: nothing there is a function. -/
def Env.value (s : Env) (p : Path) (calls : Bool := true) : Check Path := do
  match p.segments with
  | [x] =>
    if s.locals.contains x.text then return p
    if Link.keepsOption s.scope p then return p
    if F0.Modules.optionCtor x.text then return ← s.path (·.kind == .const) p
    if let some c ← s.ctor? x then return { p with segments := [c] }
    if s.builtin values x.text then return p
  | [x, _] =>
    -- `Self` before a member is a type of that name and not the receiver, so it resolves like any other.
    if s.params.contains x.text then return p
    if ← s.keepsOwner x.text then return p
  | _ => pure ()
  s.path (fun a => a.kind == .const || a.kind == .ctor || (calls && a.kind == .fn)) p

/-- What stands in front of `{ .. }`: a struct, or a constructor with named fields. -/
def Env.record (s : Env) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if x.text == "Self" then
      ensure s.receiver.isSome "unbound Self"
      return p
    if F0.Modules.optionCtor x.text && s.ctors.any (·.key == x.text) &&
        !s.scope.visible.any (fun a => a.key == x.text && a.kind == .ty) then
      -- The flat file would read it as a type of the entry.
      ensure (!s.types.contains x.text) ("ambiguous type " ++ x.text)
      return p
    if let some c ← s.ctor? x then return { p with segments := [c] }
  s.path (fun a => (a.kind == .ty && !s.isTrait a.target) || a.kind == .ctor) p

/-! ## Patterns -/

/-- A name binds in a `let`, a binder and a parameter. In an arm it binds if it is lowercase and no constructor. -/
def Env.pattern (s : Env) (binding : Bool) : Nat → Pattern → Check (Pattern × List String)
  | 0, _ => throw "depth"
  | n + 1, .mk k a => do
    let all := fun (ps : List Pattern) => do
      let rs ← ps.mapM (s.pattern binding n)
      pure (rs.map (·.1), rs.flatMap (·.2))
    let fresh := fun (x : Ident) => ensure (!s.isCtor x.text) ("ambiguous name " ++ x.text)
    match k with
    | .wild | .bool _ | .int _ | .bitVec _ => return (.mk k a, [])
    | .path p =>
      if let [x] := p.segments then
        if binding then
          fresh x
          return (.mk k a, [x.text])
        -- The type of the scrutinee says whose constructor this is.
        if F0.Modules.optionCtor x.text then return (.mk k a, [])
        -- An arm can name a constructor of the scrutinee without importing it.
        -- Keep the owner explicit so a mismatch cannot turn into a binder.
        if x.text.toList.head?.any Char.isUpper &&
            !s.locals.contains x.text && (Link.find s.scope.visible x.text).isNone then
          if let [c] := s.ctors.filter (·.key == x.text) then
            if let some owner := c.owner then
              let ty := { x with text := ← s.flat owner }
              let ctor := { x with text := ← s.flat c.target }
              return (.mk (.path { p with segments := [ty, ctor] }) a, [])
        if let some c ← s.ctor? x then return (.mk (.path { p with segments := [c] }) a, [])
        if s.builtin values x.text then return (.mk k a, [])
        if x.text.toList.head?.any Char.isLower then return (.mk k a, [x.text])
        throw ("unresolved name " ++ x.text)
      return (.mk (.path (← s.value p false)) a, [])
    | .positional p ps =>
      let (ps, xs) ← all ps
      return (.mk (.positional (← s.value p false) ps) a, xs)
    | .named p fs rest =>
      let rs ← fs.mapM fun (x, q) => match q with
        | none => do
          fresh x
          pure ((x, none), [x.text])
        | some q => do
          let (q, xs) ← s.pattern binding n q
          pure ((x, some q), xs)
      return (.mk (.named (← s.record p) (rs.map (·.1)) rest) a, rs.flatMap (·.2))
    | .tuple ps =>
      let (ps, xs) ← all ps
      return (.mk (.tuple ps) a, xs)
    | .or ps =>
      let rs ← ps.mapM (s.pattern binding n)
      let (_, xs) :: _ := rs | throw "empty alternative"
      ensure (rs.all fun (_, ys) => ys.all xs.contains && xs.all ys.contains) "alternatives bind different names"
      return (.mk (.or (rs.map (·.1))) a, xs)

def Env.match_ (s : Env) (binding : Bool) (p : Pattern) : Check (Pattern × Env) := do
  let (p, xs) ← s.pattern binding deep p
  ensure (F0.V11.distinct xs) "repeated binder"
  return (p, s.bind xs)
where deep : Nat := Link.depth

/-! ## The walk

There is no default case, so a new constructor cannot be passed over. -/

structure Walker where
  expr : Env → Expr → Check Expr
  type : Env → TypeExpr → Check TypeExpr

namespace Walker
variable (w : Walker)

def args (s : Env) (xs : List Arg) : Check (List Arg) := xs.mapM fun | .mk n e => .mk n <$> w.expr s e

def domain (s : Env) : Domain → Check Domain
  | .in_ e => .in_ <$> w.expr s e
  | .type t => .type <$> w.type s t

/-- Each binder sees those before it. -/
def binders (s : Env) : List Binder → Check (List Binder × Env)
  | [] => pure ([], s)
  | .mk p d a :: rest => do
    let d ← w.domain s d
    let (p, s) ← s.match_ true p
    let (rest, s) ← binders s rest
    return (.mk p d a :: rest, s)

def stmts (s : Env) : List Stmt → Check (List Stmt × Env)
  | [] => pure ([], s)
  | st :: rest => do
    let (st, s) ← match st with
      | .require e a => do pure (Stmt.require (← w.expr s e) a, s)
      | .let_ p t e a => do
        let t ← t.mapM (w.type s)
        let e ← w.expr s e
        let (p, s) ← s.match_ true p
        pure (.let_ p t e a, s)
      | .requireLet p e a => do
        let e ← w.expr s e
        let (p, s) ← s.match_ false p
        pure (.requireLet p e a, s)
    let (rest, s) ← stmts s rest
    return (st :: rest, s)

def block (s : Env) : Block → Check Block
  | .mk ss e a => do
    let (ss, s) ← w.stmts s ss
    return .mk ss (← w.expr s e) a

def params (s : Env) (ps : List Param) : Check (List Param × Env) := do
  let ps' ← ps.mapM fun | .mk x t a => do
    ensure (!s.isCtor x.text) ("ambiguous name " ++ x.text)
    pure (Param.mk x (← w.type s t) a)
  let functions := ps.filterMap fun
    | .mk x (.mk (.fnType ..) _) _ => some x.text
    | _ => none
  let env := s.bind (ps.map fun | .mk x _ _ => x.text)
  return (ps', { env with functions := functions ++ env.functions })

/-- A field without a value reads the name of the field. It is written out if that name changes. -/
def field (s : Env) : Ident × Option Expr → Check (Ident × Option Expr)
  | (x, some e) => do return (x, some (← w.expr s e))
  | (x, none) => do
    let p ← s.value ⟨[x], x.span⟩
    return if texts p == [x.text] then (x, none) else (x, some (.mk (.path p) x.span))

def arm (s : Env) : Arm → Check (Arm × Env)
  | .mk p e a => do
    let (p, s) ← s.match_ false p
    return (.mk p (← w.expr s e) a, s)

def kind (s : Env) (k : ExprKind) : Check ExprKind := do
  let ev := w.expr s
  match k with
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .selfValue | .hole => return k
  | .path p => return .path (← s.value p)
  | .genericPath p ts m => do
    ensure m.isNone "a member of a generic type"
    s.callable p
    return .genericPath (← s.value p) (← ts.mapM (w.type s)) m
  | .tuple xs => return .tuple (← xs.mapM ev)
  | .set xs => return .set (← xs.mapM ev)
  | .seq xs => return .seq (← xs.mapM ev)
  | .map xs => return .map (← xs.mapM fun (a, b) => do pure (← ev a, ← ev b))
  | .setOf v bs f => do
    let (bs, s) ← w.binders s bs
    return .setOf (← w.expr s v) bs (← f.mapM (w.expr s))
  | .seqOf v bs f => do
    let (bs, s) ← w.binders s bs
    return .seqOf (← w.expr s v) bs (← f.mapM (w.expr s))
  | .mapOf a b bs => do
    let (bs, s) ← w.binders s bs
    return .mapOf (← w.expr s a) (← w.expr s b) bs
  | .struct p ts fs base =>
    return .struct (← s.record p) (← ts.mapM (w.type s)) (← fs.mapM (w.field s)) (← base.mapM ev)
  | .call f xs => do
    if ← s.scope.textCallee f then return .call f (← w.args s xs)
    if let .mk (.path p) _ := f then s.callable p
    return .call (← ev f) (← w.args s xs)
  | .method r m xs => return .method (← ev r) m (← w.args s xs)
  | .field e x => return .field (← ev e) x
  | .component e i a => return .component (← ev e) i a
  | .index a b => return .index (← ev a) (← ev b)
  | .unary o e => return .unary o (← ev e)
  | .binary o a b => return .binary o (← ev a) (← ev b)
  | .range a b i => return .range (← ev a) (← ev b) i
  | .if_ c t e => return .if_ (← ev c) (← w.block s t) (← e.mapM ev)
  | .match_ e as => return .match_ (← ev e) (← as.mapM fun a => (·.1) <$> w.arm s a)
  | .guardedMatch e as => return .guardedMatch (← ev e) (← as.mapM fun (a, g) => do
      let (a, s) ← w.arm s a
      pure (a, ← g.mapM (w.expr s)))
  | .try_ e => return .try_ (← ev e)
  | .block b => return .block (← w.block s b)
  | .within n b => return .within n (← w.block s b)
  | .quant q bs b => do
    let (bs, s) ← w.binders s bs
    return .quant q bs (← w.block s b)
  | .any bs b => do
    let (bs, s) ← w.binders s bs
    match b with
    | .arms es => return .any bs (.arms (← es.mapM (w.expr s)))
    | .block b => return .any bs (.block (← w.block s b))
  | .random x e b => return .random x (← ev e) (← w.block (s.bind [x.text]) b)
  | .closure ps e => do
    let (ps, s) ← w.params s ps
    return .closure ps (← w.expr s e)
  | .lambda style ps t e => do
    let rs ← ps.mapM fun | .mk p t a => do
      let t ← t.mapM (w.type s)
      let (p, xs) ← s.pattern true Link.depth p
      pure (ClosureParam.mk p t a, xs)
    let xs := rs.flatMap (·.2)
    ensure (F0.V11.distinct xs) "repeated binder"
    return .lambda style (rs.map (·.1)) (← t.mapM (w.type s)) (← w.expr (s.bind xs) e)

def typeKind (s : Env) (k : TypeExprKind) : Check TypeExprKind := do
  let all := fun (ts : List TypeExpr) => ts.mapM (w.type s)
  match k with
  | .path p ts => return .path (← s.type p) (← all ts)
  | .anyTrait p ts => return .anyTrait (← s.trait p) (← all ts)
  | .fnType ts t => return .fnType (← all ts) (← w.type s t)
  | .tuple ts => return .tuple (← all ts)
  | .range a b i => return .range (← w.expr s a) (← w.expr s b) i

end Walker

def walker : Nat → Walker
  | 0 => ⟨fun _ _ => throw "depth", fun _ _ => throw "depth"⟩
  | n + 1 =>
    -- The level below is built only where it is used.
    ⟨fun s => fun | .mk k a => (.mk · a) <$> (walker n).kind s k,
     fun s => fun | .mk k a => (.mk · a) <$> (walker n).typeKind s k⟩

def walk : Walker := walker Link.depth

/-! ## Declarations -/

/-- The flat name of a declaration of this file. -/
def Env.own (s : Env) (x : Ident) : Check Ident := do
  let some a := s.scope.unit.symbols.find? (·.key == x.text) | throw ("unknown declaration " ++ x.text)
  return { x with text := ← s.flat a.target }

def Env.within (s : Env) (ps : List Ident) : Env := { s with params := ps.map (·.text) ++ s.params }

def fields (s : Env) (fs : List FieldDecl) : Check (List FieldDecl) :=
  fs.mapM fun f => do pure { f with ty := ← walk.type s f.ty }

/-- A function. The name of a method or an operation stays. -/
def function (s : Env) (method : Bool) (f : FnItem) : Check FnItem := do
  let name ← if method then pure f.name else s.own f.name
  let s := s.within f.typeParams
  let (params, s') ← walk.params s f.params
  return { f with name, params, ret := ← walk.type s f.ret, body := ← walk.block s' f.body }

def payload (s : Env) : Payload → Check Payload
  | .none => pure .none
  | .positional ts => .positional <$> ts.mapM (walk.type s)
  | .named fs => .named <$> fields s fs

def traitItem (s : Env) (t : TraitItem) : Check TraitItem := do
  let name ← s.own t.name
  let s := { s.within t.typeParams with inTrait := true }
  let items ← t.items.mapM fun m => do
    pure { m with params := (← walk.params s m.params).1, ret := ← walk.type s m.ret }
  return { t with name, items, laws := ← t.laws.mapM (function s true) }

def implItem (s : Env) (i : ImplItem) : Check ImplItem := do
  -- Int has no declaration to rename. Its methods share one owner across
  -- files, but their bodies use the defining file's scope.
  if s.builtin ["Int"] i.ty.text then
    ensure ((Link.pick s.scope.visible .declaration i.ty.text).isNone &&
      i.traitPath.isNone && i.typeParams.isEmpty && i.bounds.isEmpty && i.tyArgs.isEmpty &&
      i.traitArgs.isEmpty && i.items.all fun f => f.kind == .fn && !f.isSpec &&
        f.typeParams.isEmpty && f.selfParam.isSome) "expected inherent Int methods"
    let items ← i.items.mapM (function { s with receiver := some i.ty.text } true)
    return { i with items }
  let some a := s.scope.unit.symbols.find? (·.key == i.ty.text) | throw "unknown impl owner"
  ensure (a.kind == .ty && !s.isTrait a.target) "unknown impl owner"
  let s := { s.within i.typeParams with receiver := some a.target }
  return { i with
    bounds := ← i.bounds.mapM fun b => do pure { b with traits := ← b.traits.mapM s.trait }
    traitPath := ← i.traitPath.mapM s.trait
    traitArgs := ← i.traitArgs.mapM (walk.type s)
    ty := { i.ty with text := ← s.flat a.target }
    tyArgs := ← i.tyArgs.mapM (walk.type s)
    items := ← i.items.mapM (function s true) }

/-! ## Models -/

/-- What a model says about its own check, such as `expect = invariant(State::ok)`. The word in front is no name. -/
def expectation (s : Env) : Expr → Check Expr
  | .mk (.call f xs) a => do return .mk (.call f (← walk.args s xs)) a
  | .mk (.path ⟨[x], b⟩) a => pure (.mk (.path ⟨[x], b⟩) a)
  | e => walk.expr s e

/-- The types that `symmetry` lists are no values. -/
def listed (s : Env) : Expr → Check Expr
  | .mk (.path p) a => do return .mk (.path (← s.type p)) a
  | .mk (.seq xs) a => do
    return .mk (.seq (← xs.mapM fun
      | .mk (.path p) b => do pure (.mk (.path (← s.type p)) b)
      | _ => throw "expected symmetry type")) a
  | _ => throw "expected symmetry list"

def refinement (s : Env) (r : Refinement) : Check Refinement := do
  return { r with spec := ← s.path (·.kind == .spec) r.spec, map := ← s.value r.map }

/-- For a bare value in a model binding, Spock's `path_expr` looks up a constant before
`resolve_ctor` consults the declared type. A constructor of that type need not be in scope.
Model atoms are already disjoint from every declaration. -/
def modelValue (s : Env) (name : Ident) (e : Expr) : Check Expr := do
  let .mk (.path ⟨[x], b⟩) a := e | return ← walk.expr s e
  if s.locals.contains x.text then return e
  if let some sym := Link.find s.scope.visible x.text then
    if sym.kind == .const then
      return .mk (.path ⟨[{ x with text := ← s.flat sym.target }], b⟩) a
    -- A selective import can rename the value. Its spelling here need not be a constructor name.
    return ← walk.expr s e
  let some (.const decl) := s.scope.unit.file.ast.items.find? (fun
    | .const c => c.name.text == name.text
    | _ => false) | return ← walk.expr s e
  if let .mk (.path p []) _ := decl.ty then
    if let .ok (ty, _, []) := Link.symbol s.scope p then
      let owner := s.owner (s.aliases.length + 1) ty.target
      if let some c := s.ctors.find? (fun c => c.owner == some owner && c.key == x.text) then
        return .mk (.path ⟨[{ x with text := ← s.flat c.target }], b⟩) a
  walk.expr s e

def entry (s : Env) : ModelEntry → Check ModelEntry
  | .atoms t xs a => do return .atoms (← s.own t) xs a
  | .const x e a => do return .const (← s.own x) (← modelValue s x e) a
  | .set k v a => do
    let v ← if k.text == "expect" then expectation s v else
      if k.text == "symmetry" then listed s v else walk.expr s v
    return .set k v a
  | .spec p a => do return .spec (← s.path (·.kind == .spec) p) a
  | .refines rs a => do return .refines (← rs.mapM (refinement s)) a
  | .type p ts t a => do
    let p ← s.path (·.kind == .ty) p
    return .type p (← ts.mapM (walk.type s)) (← walk.type s t) a

/-- What an entry is about. Bindings of two effects are two entries, unlike in the linkers. -/
def key : ModelEntry → String
  | .type p .. => "type:" ++ String.intercalate "::" (texts p)
  | e => F0.Modules.key e

/-- The entries of a model with those of its bases, as `merge_models` has them. An own entry takes the place of the
inherited one about the same thing, and the others follow. A spec takes the place of what it says. -/
def merged (file : String) (models : List ModelItem) (x : ModelItem) : Nat → Check (List (ModelEntry × Origin))
  | 0 => throw "cyclic model base"
  | n + 1 => do
    let own := x.entries.zipIdx.map fun (e, i) => (e, Origin.entry file x.name.text i)
    let keys := x.entries.map key
    ensure (F0.V11.distinct keys) "duplicate model setting"
    let some base := x.base | return own
    let [parent] := models.filter (·.name.text == base.text) | throw "unresolved model base"
    let prior ← merged file models parent n
    let prior := prior.filter fun (e, _) =>
      !(keys.contains "spec" && ["init", "next", "fairness"].contains (key e) && !keys.contains (key e))
    return own.foldl (fun es e =>
      if es.any (key ·.1 == key e.1) then es.map fun old => if key old.1 == key e.1 then e else old
      else es ++ [e]) prior

/-- The entries that give a struct to more than one effect. -/
def copiesOf (es : List ModelEntry) : List Copy :=
  let bs := (es.filterMap (·.handler?)).map fun (e, h) => (e.text, h.text)
  (bs.filter fun (_, h) => Nat.blt 1 (bs.countP (·.2 == h))).map fun (e, h) => ⟨e, h, h ++ " as " ++ e⟩

/-- The binding of an effect to its copy. -/
def rebind (cs : List Copy) (e : ModelEntry) : ModelEntry := match e, e.handler? with
  | .type p ts (.mk (.path ⟨[h], a⟩ us) b) c, some (i, _) =>
    match cs.find? fun k => k.effect == i.text && k.handler == h.text with
    | some k => .type p ts (.mk (.path ⟨[{ h with text := k.name }], a⟩ us) b) c
    | none => e
  | _, _ => e

/-! ## All files -/

/-- The file as the linker's scopes read it: an effect is a type without fields, and nothing that they refuse is
left. -/
def stub (f : SourceFile) : SourceFile :=
  { f with ast := ⟨f.ast.items.filterMap fun
    | .trait t => some (.struct ⟨t.name, [], [], [], t.span⟩)
    | .struct s => some (.struct { s with typeParams := [], derived := [] })
    | .type t => some (.type { t with typeParams := [] })
    | .impl _ => none
    | i => some i⟩ }

/-- The flat name of a symbol: the name itself in the entry, and behind its module elsewhere. -/
def nameOf (g : Graph) (u : UnitInfo) (x : Symbol) : String :=
  if u.file.path == g.entry then x.key else (u.file.module.getD "") ++ "::" ++ x.key

/-- What no linker looks at: methods and operations, by the target of their type or effect. -/
def membersOf (u : UnitInfo) (items : List Item) : List (String × String) :=
  let target := fun (x : String) => ((Link.pick u.symbols .declaration x).map (·.target)).toList
  items.flatMap fun
    | .trait t => (target t.name.text).flatMap fun a => t.items.map (a, ·.name.text)
    | .impl i =>
      let owners := target i.ty.text
      let owners := if owners.isEmpty && i.ty.text == "Int" then ["Int"] else owners
      owners.flatMap fun a => i.items.map (a, ·.name.text)
    | .struct s => (target s.name.text).flatMap fun a => s.derived.map (a, ·.name.text)
    | _ => []

/-- The target of an alias that is a name. -/
def aliasesOf (s : Scope) (items : List Item) : List (String × String) :=
  items.filterMap fun
    | .type ⟨x, _, .alias (.mk (.path p []) _), _⟩ =>
      match Link.pick s.unit.symbols .declaration x.text, Link.symbol s p with
      | some a, .ok (b, _, []) => some (a.target, b.target)
      | _, _ => none
    | _ => none

/-- One flat file, and where everything in it comes from. The lists are empty if the source stays as it is. -/
structure Flat where
  graph : Graph
  /-- The place of each declaration of the flat file, in order. A copy of a handler has the place of its source. -/
  items : List Place
  /-- For model `m`, the origin of each entry, in order. The entries of the model and its bases come first. -/
  origins : List Origin
  copies : List Copy

def itemSpan : Item → Span
  | .test t => t.span | .use u => u.span | .const c => c.span | .type t => t.span | .struct s => s.span
  | .trait t => t.span | .impl i => i.span | .fn f => f.span | .spec s => s.span | .model m => m.span
  | .interface i => i.span

def entrySpan : ModelEntry → Span
  | .atoms _ _ a | .const _ _ a | .set _ _ a | .spec _ a | .refines _ a | .type _ _ _ a => a

/-- The declaration of the source at a place. -/
def itemAt (g : Graph) (p : Place) : Option Item :=
  (g.files.find? (·.path == p.file)).bind (·.ast.items[p.index]?)

def modelItems (items : List Item) : List ModelItem := items.filterMap fun | .model x => some x | _ => none

def givenSpan : Surface.Given → Span
  | .type _ _ a | .const _ _ a => a

/-- The span in the source of what an origin names. -/
def Origin.span (g : Graph) : Origin → Option Span
  | .entry file model position => do
    let f ← g.files.find? (·.path == file)
    let x ← (modelItems f.ast.items).find? (·.name.text == model)
    entrySpan <$> x.entries[position]?
  | .value p => match itemAt g p with
    | some (.const c) => if c.value.isSome then some c.span else none
    | _ => none
  | .given p position => match itemAt g p with
    | some (.use u) => givenSpan <$> u.givens[position]?
    | _ => none

/-- The name that a declaration gives, if it gives one. -/
def nameAt : Item → Option String
  | .const c => some c.name.text | .type t => some t.name.text | .struct s => some s.name.text
  | .trait t => some t.name.text | .fn f => some f.name.text
  | _ => none

/-- A declaration at place `j` of the flat file is the one that the record names, by its span there. -/
def Flat.itemOk (n : Flat) (g : Graph) (j : Nat) (i : Item) : Bool :=
  (n.items[j]?.bind (itemAt g)).any fun i' => decide (itemSpan i' = itemSpan i)

/-- So is an entry of the flat model. -/
def Flat.entryOk (n : Flat) (g : Graph) (j : Nat) (e : ModelEntry) : Bool :=
  (n.origins[j]?.bind (·.span g)).any fun a => decide (a = entrySpan e)

/-- An import, or a model of an imported file. Nothing else may be left out. -/
def leaves (g : Graph) (f : SourceFile) : Item → Bool
  | .use _ => true
  | .model _ => f.path != g.entry
  | _ => false

/-- What the walk has to have kept, checked on its result: every declaration and every entry stands where the record
says, no two declarations share a name, and no declaration and no entry of the model itself is missing. -/
def Flat.sound (n : Flat) (g : Graph) (m : String) : Bool := match n.graph.files with
  | [f] => f.ast.items.zipIdx.all (fun (i, j) => n.itemOk g j i) &&
      F0.V11.distinct (f.ast.items.filterMap nameAt) &&
      g.files.all (fun s => s.ast.items.zipIdx.all fun (i, k) =>
        leaves g s i || n.items.any fun p => decide (p = ⟨s.path, k⟩)) &&
      match Handle.modelsOf m f.ast.items,
        (g.files.filter (·.path == g.entry)).flatMap (Handle.modelsOf m ·.ast.items) with
      | [x], [source] => x.base.isNone && F0.V11.distinct (x.entries.map key) &&
          x.entries.zipIdx.all (fun (e, j) => n.entryOk g j e) &&
          (List.range source.entries.length).all fun i => n.origins.any fun o => decide (o = .entry g.entry m i)
      | _, _ => false
  | _ => false

/-- Rust lifts local effects before looking up operations on the handler. A single
implementation can supply several effects with the same operations. Keep each
copy separate and let Handle.conforms check its signatures against that effect. -/
private def sharedOperations (items : List Item) (handler source dest : String) : Bool := Id.run do
  let [i] := (items.filterMap fun
    | .impl i => if i.ty.text == handler && i.traitPath.isSome then some i else none
    | _ => none) | return false
  let effect := fun name => (Handle.traitsOf items).find? fun t =>
    t.name.text == name && t.keyword == .effect && t.typeParams.isEmpty
  let some src := effect source | return false
  let some dst := effect dest | return false
  return i.traitArgs.isEmpty && src.items.length == dst.items.length &&
    src.items.all fun a => dst.items.any fun b => a.name.text == b.name.text

/-- The walk over all files. -/
def build (g : Graph) (m : String) : Check Flat := do
  ensure (!g.files.any (·.ast.items.any fun | .test _ | .interface _ => true | _ => false)) "a test or an interface"
  -- The loader only sees the flat file, where the constants of the other files have other names.
  if let .error _ := orderedFiles g then throw "constant cycle"
  let scopes ← Link.scopes { g with files := g.files.map stub }
  for s in scopes do s.plainOptions
  -- The scopes of the stubs, with the files as they are.
  let all ← scopes.mapM fun s => do
    let some f := g.files.find? (·.path == s.unit.file.path) | throw "unknown file"
    pure (f, { s with unit := { s.unit with file := f } })
  let names := all.flatMap fun (_, s) => s.unit.symbols.map fun x => (x.target, nameOf g s.unit x)
  let declared := all.flatMap fun (_, s) => s.unit.symbols.filter (Link.space ·.kind == .declaration)
  ensure (F0.V11.distinct (declared.map fun x => (names.lookup x.target).getD "")) "canonical name collision"
  -- As in the engine, a type has one method of a name, also if two effects ask for one. The copies must not hide it.
  let members := all.flatMap fun (f, s) => membersOf s.unit f.ast.items
  ensure (F0.V11.distinct (members.map fun (a, x) => a ++ "::" ++ x)) "a method is defined twice"
  let traits := all.flatMap fun (f, s) => f.ast.items.flatMap fun
    | .trait t => ((Link.pick s.unit.symbols .declaration t.name.text).map (·.target)).toList
    | _ => []
  let env := fun (s : Scope) => ({
    scope := s, names, traits
    keys := declared.map (·.key)
    types := (declared.filter (·.kind == .ty)).filterMap fun x => names.lookup x.target
    ctors := declared.filter (·.kind == .ctor)
    members
    aliases := all.flatMap fun (f, s) => aliasesOf s f.ast.items } : Env)
  -- The models of the entry. Atoms are names in the entry, for the model that gives them.
  let some (first, root) := all.find? (·.1.path == g.entry) | throw "no entry"
  let models := modelItems first.ast.items
  let atoms := fun (es : List ModelEntry) =>
    es.flatMap fun | .atoms _ xs _ => xs.map (·.text) | _ => ([] : List String)
  let inherits := fun (x : ModelItem) => do
    let raw ← merged g.entry models x (models.length + 1)
    let xs := atoms (raw.map (·.1))
    ensure (F0.V11.distinct xs && !xs.any (declared.map (·.key)).contains) "ambiguous atom"
    pure (raw, xs)
  -- Each model gets its names first, so that two spellings of one effect are one entry.
  let named ← models.mapM fun x => do
    let (_, xs) ← inherits x
    pure { x with entries := ← x.entries.mapM (entry ((env root).bind xs)) }
  let whole ← named.mapM fun x => do pure (x, ← merged g.entry named x (named.length + 1))
  let [(_, chosen)] := whole.filter (·.1.name.text == m) | throw "no such model"
  let copies := copiesOf (chosen.map (·.1))
  let [selected] := models.filter (·.name.text == m) | throw "no such model"
  let (_, known) ← inherits selected
  -- The constants with a value, and what the imports give. Each is an entry at the end of every model, so the entries
  -- that a model writes keep their places.
  let mut consts : List (ModelEntry × Origin) := []
  let mut types : List (String × TypeExpr) := []
  for (f, s) in all do
    let here := if f.path == g.entry then (env s).bind known else env s
    for (i, at_) in f.ast.items.zipIdx do
      if let .const c := i then
        if let some v := c.value then
          consts := (.const (← here.own c.name) (← walk.expr here v) c.span, .value ⟨f.path, at_⟩) :: consts
    for e in s.imports do
      let some (_, index) := f.ast.items.zipIdx.find? fun | (.use u, _) => u.span == e.site.span | _ => false
        | throw "unknown import"
      for (a, i) in e.site.givens.zipIdx do
        match a with
        | .const x v a =>
          let some t := e.dest.symbols.find? (fun a => a.key == x.text && a.kind == .const)
            | throw ("no constant " ++ x.text)
          let name := { x with text := ← here.flat t.target }
          consts := (.const name (← walk.expr here v) a, .given ⟨f.path, index⟩ i) :: consts
        | .type x t _ =>
          let some a := e.dest.symbols.find? (fun a => a.key == x.text && a.kind == .ty) | throw ("no type " ++ x.text)
          types := (a.target, ← walk.type here t) :: types
  ensure (F0.V11.distinct (types.map (·.1))) "duplicate argument"
  let values := consts.reverse
  ensure (F0.V11.distinct ((chosen ++ values).map (key ·.1))) "constant bound twice"
  -- The declarations, a unit after those that it imports.
  let mut out : List (Item × Place) := []
  for (f, s) in all do
    let entry? := f.path == g.entry
    let s := if entry? then (env s).bind known else env s
    for (i, at_) in f.ast.items.zipIdx do
      let put := fun (i : Item) => (i, Place.mk f.path at_)
      let target := fun (x : Ident) => ((Link.pick s.scope.unit.symbols .declaration x.text).map (·.target)).getD ""
      -- The copies of the handler with this target, each with the names that its declarations have.
      let copied := fun (t : String) => do
        let x ← s.flat t
        pure ((copies.filter (·.handler == x)).map fun c => (c, { s with names := (t, c.name) :: s.names }))
      let made : List Item ← match i with
        | .use _ | .test _ | .interface _ => pure []
        | .model x => if !entry? then pure [] else do
          let some (x, es) := whole.find? (·.1.name.text == x.name.text) | throw "no such model"
          let es := if x.name.text == m then es.map (rebind copies ·.1) else es.map (·.1)
          pure [.model { x with base := none, entries := es ++ values.map (·.1) }]
        | .const c => do pure [.const { c with name := ← s.own c.name, ty := ← walk.type s c.ty, value := none }]
        | .type t => do
          let name ← s.own t.name
          let s := s.within t.typeParams
          let given := types.find? (·.1 == target t.name)
          let def_ ← match t.def_, given with
            | .atoms, some (_, u) => pure (TypeDef.alias u)
            | _, some _ => throw "non-abstract type argument"
            | .atoms, none => pure .atoms
            | .alias u, none => .alias <$> walk.type s u
            | .variant cs, none => .variant <$> cs.mapM fun c => do
              pure { c with name := ← s.own c.name, payload := ← payload s c.payload }
          pure [.type { t with name, def_ }]
        | .struct x => do
          let read := fun (s : Env) => do
            let name ← s.own x.name
            let s := { s.within x.typeParams with receiver := some (target x.name) }
            let derived ← x.derived.mapM (function s true)
            pure (Item.struct { x with name, fields := ← fields s x.fields, derived })
          pure ((← read s) :: (← (← copied (target x.name)).mapM (read ·.2)))
        | .trait t => do pure [.trait (← traitItem s t)]
        | .impl x => do
          let plain ← implItem s x
          let cs ← if s.builtin ["Int"] x.ty.text then pure [] else copied (target x.ty)
          match plain.traitPath with
          -- Distinct implementations stay with the effect that declared them.
          | some p => match cs.find? fun (c, _) => texts p == [c.effect] with
            | some (own, ownEnv) => do
              let mut impls := [Item.impl (← implItem ownEnv x)]
              if g.files.length == 1 then
                for (other, copy) in cs do
                  if other.effect != own.effect &&
                      sharedOperations f.ast.items x.ty.text own.effect other.effect then
                    let cloned ← implItem copy x
                    let path := { p with segments := p.segments.map fun id => { id with text := other.effect } }
                    impls := impls ++ [.impl { cloned with traitPath := some path }]
              pure impls
            | none => pure [.impl plain]
          | none => do pure (.impl plain :: (← cs.mapM fun (_, s) => .impl <$> implItem s x))
        | .fn f => do pure [.fn (← function s false f)]
        | .spec x => do
          ensure (F0.V11.distinct (x.entries.map key)) "duplicate spec setting"
          pure [.spec { x with name := ← s.own x.name, entries := ← x.entries.mapM (entry s) }]
      out := (made.map put).reverse ++ out
  let done := out.reverse
  return {
    graph := { g with files := [{ first with ast := ⟨done.map (·.1)⟩ }], lowered := [] }
    items := done.map (·.2), origins := (chosen ++ values).map (·.2), copies }

def flat (g : Graph) (m : String) : Check Flat := match build g m with
  | .error e => .error e
  | .ok n => if n.sound g m then .ok n else .error "a declaration without its place"

/-- One file for all of them, if that is needed. Otherwise nothing changes. -/
def flatten (g : Graph) (m : String) : Check Flat := if needed g then flat g m else .ok ⟨g, [], [], []⟩

/-! ## What the record is good for -/

theorem flat_sound {g m n} (h : flat g m = .ok n) : n.sound g m = true := by
  unfold flat at h
  split at h <;> try contradiction
  split at h <;> cases h
  assumption

/-- With nothing to do, the source stays as it is. -/
theorem flatten_plain {g m} (free : needed g = false) : flatten g m = .ok ⟨g, [], [], []⟩ := by
  simp only [flatten, free, Bool.false_eq_true, ite_false]

theorem flatten_needed {g m n} (busy : needed g = true) (h : flatten g m = .ok n) : flat g m = .ok n := by
  simpa only [flatten, busy, ite_true] using h

theorem all_zipIdx {α} {xs : List α} {f : α → Nat → Bool} (h : xs.zipIdx.all (fun (x, j) => f x j) = true)
    {j : Nat} {x} (at_ : xs[j]? = some x) : f x j = true := by
  have m : (x, j) ∈ xs.zipIdx := List.mem_zipIdx_iff_getElem?.mpr at_
  exact List.all_eq_true.mp h _ m

/-- The flat file and its model, with what the record says of them. -/
structure Placed (g : Graph) (m : String) (n : Flat) (f : SourceFile) (x : ModelItem) : Prop where
  file : n.graph.files = [f]
  model : Handle.modelsOf m f.ast.items = [x]
  base : x.base = none
  /-- Each declaration is one of the source, at the place in the record and with its span. -/
  item : ∀ {j : Nat} {i}, f.ast.items[j]? = some i →
    ∃ p i', n.items[j]? = some p ∧ itemAt g p = some i' ∧ itemSpan i' = itemSpan i
  /-- Each entry is an entry, a value or an argument of the source, at its origin and with its span. -/
  entry : ∀ {j : Nat} {e}, x.entries[j]? = some e →
    ∃ o, n.origins[j]? = some o ∧ o.span g = some (entrySpan e)
  /-- **Nothing is merged.** No two declarations of the flat file share a name, and no two entries a key. -/
  names : F0.V11.distinct (f.ast.items.filterMap nameAt) = true
  keys : F0.V11.distinct (x.entries.map key) = true
  /-- **Nothing is lost.** Every declaration of every file is there, but for imports and the models of imported
  files. -/
  whole : ∀ s ∈ g.files, ∀ {k : Nat} {i}, s.ast.items[k]? = some i → leaves g s i = false → ⟨s.path, k⟩ ∈ n.items
  /-- Every entry that the model itself writes is there. -/
  own : ∃ source, (g.files.filter (·.path == g.entry)).flatMap (Handle.modelsOf m ·.ast.items) = [source] ∧
    ∀ i, i < source.entries.length → Origin.entry g.entry m i ∈ n.origins

theorem flat_placed {g m n} (h : flat g m = .ok n) : ∃ f x, Placed g m n f x := by
  have s := flat_sound h
  unfold Flat.sound at s
  split at s <;> try contradiction
  rename_i f file
  simp only [Bool.and_eq_true] at s
  obtain ⟨⟨⟨items, names⟩, whole⟩, s⟩ := s
  split at s <;> try contradiction
  rename_i x source model only
  simp only [Bool.and_eq_true] at s
  obtain ⟨⟨⟨base, keys⟩, entries⟩, own⟩ := s
  refine ⟨f, x, file, model, Option.isNone_iff_eq_none.mp base, fun {j i} at_ => ?_, fun {j e} at_ => ?_, names, keys,
    fun s ms {k i} at_ stays => ?_, source, only, fun i lt => ?_⟩
  · have k := all_zipIdx (f := fun i j => n.itemOk g j i) items at_
    simp only [Flat.itemOk, Option.any_eq_true_iff_get, Option.isSome_iff_exists] at k
    obtain ⟨⟨i', there⟩, same⟩ := k
    simp only [there, Option.get_some, decide_eq_true_eq] at same
    obtain ⟨p, place, at'⟩ := Option.bind_eq_some_iff.mp there
    exact ⟨p, i', place, at', same⟩
  · have k := all_zipIdx (f := fun e j => n.entryOk g j e) entries at_
    simp only [Flat.entryOk, Option.any_eq_true_iff_get, Option.isSome_iff_exists] at k
    obtain ⟨⟨a, there⟩, same⟩ := k
    simp only [there, Option.get_some, decide_eq_true_eq] at same
    obtain ⟨o, place, at'⟩ := Option.bind_eq_some_iff.mp there
    exact ⟨o, place, by rw [at', same]⟩
  · have k := all_zipIdx (f := fun i k => leaves g s i || n.items.any fun p => decide (p = ⟨s.path, k⟩))
      (List.all_eq_true.mp whole s ms) at_
    simp only [stays, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at k
    obtain ⟨p, mp, rfl⟩ := k
    exact mp
  · have k := List.all_eq_true.mp own i (List.mem_range.mpr lt)
    simp only [List.any_eq_true, decide_eq_true_eq] at k
    obtain ⟨o, mo, rfl⟩ := k
    exact mo

/-! ## The verdicts

They are those of `V11Compose` on the one file, and its places are those of the flat model. `Flat.origins` has
the place in the source of each. -/

def SafeI (g : Graph) (m : String) (route : Route) (scope : Coverage) : Prop :=
  ∃ n, flatten g m = .ok n ∧ SafeQ n.graph m route scope

def ViolationI (g : Graph) (m : String) (route : Route) (scope : Coverage) (tr : List V) (f : Failed) : Prop :=
  ∃ n, flatten g m = .ok n ∧ ViolationQ n.graph m route scope tr f

def SilentI (g : Graph) (m : String) : Prop :=
  ∀ route scope, ¬ SafeI g m route scope ∧ ∀ tr f, ¬ ViolationI g m route scope tr f

/-- No model has both verdicts by one route. -/
theorem exclusiveI {g m route scope scope' tr f} (s : SafeI g m route scope) : ¬ ViolationI g m route scope' tr f := by
  rintro ⟨n', e', v⟩
  obtain ⟨n, e, s⟩ := s
  cases Except.ok.inj (e.symm.trans e')
  exact Compose.exclusiveQ s v

/-- **Preservation.** Where there is nothing to do, the verdicts are those of `V11Compose`. -/
theorem safeI_plain {g m route scope} (free : needed g = false) : SafeI g m route scope ↔ SafeQ g m route scope := by
  constructor
  · rintro ⟨n, e, s⟩
    cases Except.ok.inj ((flatten_plain free).symm.trans e)
    exact s
  · exact fun s => ⟨_, flatten_plain free, s⟩

theorem violationI_plain {g m route scope tr f} (free : needed g = false) :
    ViolationI g m route scope tr f ↔ ViolationQ g m route scope tr f := by
  constructor
  · rintro ⟨n, e, s⟩
    cases Except.ok.inj ((flatten_plain free).symm.trans e)
    exact s
  · exact fun s => ⟨_, flatten_plain free, s⟩

/-- A source that the pass refuses has no verdict. No reader that asks for less is tried. -/
theorem silentI_of_refused {g m why} (h : flatten g m = .error why) : SilentI g m :=
  fun _ _ => ⟨fun ⟨_, e, _⟩ => (nomatch h.symm.trans e), fun _ _ ⟨_, e, _⟩ => (nomatch h.symm.trans e)⟩

/-- Neither has one whose flat file has none. -/
theorem silentI_of_flat {g m n} (h : flatten g m = .ok n) (no : SilentQ n.graph m) : SilentI g m := by
  refine fun route scope => ⟨fun ⟨n', e, s⟩ => ?_, fun tr f ⟨n', e, v⟩ => ?_⟩
  · cases Except.ok.inj (h.symm.trans e)
    exact (no route scope).1 s
  · cases Except.ok.inj (h.symm.trans e)
    exact (no route scope).2 tr f v

end F0.V11.Import
