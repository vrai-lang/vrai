import Integrated

/-!
# The fallback linker

The pinned v1.0 linker decides whenever it can (`link_prior`). When it refuses, `resolve` reads the graph
again and also accepts:

- a question mark in an imported function and the built-in Result constructors;
- guarded ranking cases and levels without a helper;
- a tuple pattern;
- a struct binding across modules;
- a pattern inside a pattern, under a named or a positional constructor;
- one name for a spec and a model of one file;
- separate parameters on repeated imports and their nested imports;
- applications of past-time operators to linked predicates;
- a statement-free `within` block around a deadline property;
- a one-state `fn` predicate with a named parameter and optional type annotations;
- a bare `expect = ok`, `deadlock`, `empty_init`, `invariant`, `step_property` or `property`, whose word it keeps,
  and named invariant and property expectations, where it links only the reference.

Everything else is refused as before, with the pinned text. Most of this file repeats the pinned
walk, because that walk calls its own pattern reader at every level. What needs no change is used
as it is.

A bare constructor is read by the type its position expects. The pinned walk does not know that type
inside a tuple, after `require let`, in what `push` or a constructor takes, in the elements of a
comprehension, beside a set operator, or in what `elements()` gives. This one does. Where the type is
still unknown, a name that several types share is refused, as before.

The engine finds a refinement's target among the specs only, so a model may have the name of a
spec. Fieldless constructors of different types can also share a spelling. The expected type
or an explicit qualifier chooses the owner.
-/

namespace F0.V11.Link
open Surface
open F0.Modules (optionCtor Check Edge Hint Kind Result Scope Symbol Types UnitInfo Walker distinct hasChar
  inherited key moduleParts require visit)

/-! ## Names -/

inductive Space where
  | declaration | model
  deriving BEq

def space : Kind → Space
  | .model => .model
  | _ => .declaration

def pick (xs : List Symbol) (sp : Space) (x : String) : Option Symbol :=
  xs.find? fun s => space s.kind == sp && s.key == x

/-- What a path means: a declaration, or else a model, which every caller refuses by its kind. -/
def find (xs : List Symbol) (x : String) : Option Symbol :=
  (pick xs .declaration x).orElse fun _ => pick xs .model x

/-- No two of these share a name, except a spec and a model. -/
def apart (xs : List Symbol) (name : Symbol → String) (others : List String) (why : String) :
    Check Unit := do
  distinct ((xs.filter (·.kind != .spec)).map name ++ others) why
  distinct ((xs.filter (·.kind != .model)).map name ++ others) why

/-- The namespace needs one symbol per spelling. Multiple fieldless constructors can
share it. Payload fields are keyed by that symbol, so keep their names distinct.
Only this name check sees the reduced list. The walk sees every declaration. -/
private def declarations (items : List Item) : Check (List Item) := do
  let empty := fun (c : CtorDecl) => match c.payload with
    | .none | .named [] | .positional [] => true
    | _ => false
  let mut seen := []
  let mut out := []
  for item in items do
    let .type t := item | out := item :: out; continue
    let .variant cs := t.def_ | out := item :: out; continue
    distinct (cs.map (·.name.text)) "duplicate declaration"
    let keep := cs.filter fun c => !empty c || !seen.contains c.name.text
    seen := (cs.filter empty).map (·.name.text) ++ seen
    out := .type { t with def_ := .variant keep } :: out
  return out.reverse

/-- The pinned reader of one file, once without its models and once without its specs. -/
def describe (file : SourceFile) (entry : Bool) (shared : Bool := false) : Check UnitInfo := do
  let items ← if shared then declarations file.ast.items else pure file.ast.items
  let only := fun (keep : Item → Bool) => { file with ast := ⟨items.filter keep⟩ }
  let unit ← F0.Modules.describe (only fun | .model _ => false | _ => true) entry
  let models ← F0.Modules.describe (only fun | .spec _ => false | _ => true) entry
  return { unit with file, symbols := models.symbols.filter (·.kind == .model) ++ unit.symbols }

def edge (units : List UnitInfo) (src : UnitInfo) (u : UseItem) : Check Edge := do
  let dirs := u.module.dirs.map (·.text)
  let leaf := u.module.file.text
  let lookup := fun xs => units.find? (·.file.module == some (String.intercalate "::" xs))
  let mk := fun dst alias opened => Edge.mk src.file.path dst u alias opened
  let select := fun (dst : UnitInfo) (x : String) (alias : Option Ident) => do
    let some s := pick dst.symbols .declaration x | do
      require (pick dst.symbols .model x).isNone "private model"
      throw "unresolved import name"
    pure { s with key := (alias.map (·.text)).getD x }
  let some dst := lookup (dirs ++ [leaf]) | do
    let .path := u.imports | throw "unresolved import"
    require (!dirs.isEmpty && u.givens.isEmpty) "unresolved import"
    let some dst := lookup dirs | throw "unresolved import"
    return mk dst none [← select dst leaf u.alias]
  match u.imports with
  | .path => return mk dst (some ((u.alias.map (·.text)).getD leaf)) []
  | .glob | .list _ =>
    require (u.alias.isNone && u.givens.isEmpty) "invalid item import"
    let opened ← match u.imports with
      | .list xs => do
        require (!xs.isEmpty) "empty import"
        xs.mapM fun x => select dst x.name.text x.alias
      | _ => pure (dst.symbols.filter (space ·.kind == .declaration))
    return mk dst none opened

def scope (units : List UnitInfo) (unit : UnitInfo) : Check Scope := do
  let imports ← unit.uses.mapM (edge units unit)
  let visible := unit.symbols ++ imports.flatMap (·.opened)
  apart visible (·.key) (imports.filterMap (·.alias)) "ambiguous import"
  return { unit, imports, visible, members := units.flatMap (·.members) }

/-- Spock's `units` shares a dependency when the use has no givens and the
file has no abstract types or unbound constants (`file_has_unbound_params`). -/
private def shareable (e : Edge) : Bool :=
  e.site.givens.isEmpty && !e.dest.file.ast.items.any fun
    | .type t => match t.def_ with | .atoms => true | _ => false
    | .const c => c.value.isNone
    | _ => false

/-- Lookups follow an instance across each segment of a qualified name.
The file path suffices for an ordinary module. A copied module has a
parameter, and every declaration in it has the instance's qualification.
Use one such target as its link key, checked for uniqueness below. -/
private def linkKey (u : UnitInfo) : String :=
  match u.symbols with
  | x :: _ =>
    if x.target == x.key || x.target == u.file.path ++ "#" ++ x.key then u.file.path
    else x.target
  | [] => u.file.path

/-- Spock gives each parameterized import its own declarations. Keep the file
and spans for provenance, and qualify the targets, including constructor and
method owners, by the importing instance and local name. -/
private def instantiate (entry : String) (parent : UnitInfo) (e : Edge) : Check Edge := do
  let some a := e.alias | throw "multiple parameterized instances"
  require (!e.site.givens.isEmpty && !a.isEmpty && !hasChar a '#')
    "multiple parameterized instances"
  let instanceName := if e.source == entry then a else linkKey parent ++ "#" ++ a
  -- Leave the final component intact for the CLI's declaration check.
  let qualify := fun x => instanceName ++ "#" ++ x
  let symbols := e.dest.symbols.map fun x =>
    { x with target := qualify x.target, owner := x.owner.map qualify }
  let members := e.dest.members.map fun (t, m) => (qualify t, m)
  return { e with dest := { e.dest with symbols, members } }

/-- Visit parents before children so each use has its arguments in the
right scope. Restore dependency order for the declaration reader. -/
private def separate (entry : String) (ordered : List Scope) (repeated : List String) :
    Check (List Scope) := do
  let mut all : List Scope := []
  for s in ordered.reverse do
    let incoming := (all.flatMap (·.imports)).filter (·.dest.file.path == s.unit.file.path)
    let copies := incoming.length > 1 && incoming.any fun e => !e.site.givens.isEmpty
    let units := if copies then incoming.map (·.dest) else [s.unit]
    let scopes ← units.mapM fun unit => do
      let imports ← s.imports.mapM fun e => do
        if repeated.contains e.dest.file.path || (copies && !shareable e) then
          instantiate entry unit e
        else pure e
      return { s with unit, imports, visible := unit.symbols ++ imports.flatMap (·.opened) }
    all := scopes ++ all
  apart (all.flatMap (·.unit.symbols)) (·.target) [] "canonical name collision"
  distinct (all.map fun s => linkKey s.unit) "ambiguous import instance"
  let members := all.flatMap (·.unit.members)
  -- Only the lookup table uses instance keys. Givens retain source paths.
  let links := all.flatMap fun s => s.imports.map fun e => { e with source := linkKey s.unit }
  return all.map fun s => { s with members, links }

def scopes (g : Graph) (instances : Bool := false) (shared : Bool := false) : Check (List Scope) := do
  let first :: _ := g.files | throw "no entry"
  require (first.path == g.entry) "wrong entry"
  distinct (g.files.map (·.path)) "duplicate file"
  distinct (g.files.filterMap (·.module)) "ambiguous module"
  for f in g.files do
    if f.path != g.entry then
      let some m := f.module | throw "missing module"
      let parts := moduleParts m
      require (parts.all fun x => !x.isEmpty && !hasChar x '/' && !hasChar x '.') "invalid module"
      -- SourceRoot.dir_path reports "." for the current directory, but
      -- module_file joins the module onto an empty path in that case.
      let prefixPath := if g.root == "." then "" else g.root ++ "/"
      require (f.path == prefixPath ++ String.intercalate "/" parts ++ ".spock") "module path"
  let units ← g.files.mapM fun f => describe f (f.path == g.entry) shared
  apart (units.flatMap (·.symbols)) (·.target) [] "canonical name collision"
  let all ← units.mapM (scope units)
  let edges := all.flatMap (·.imports)
  let order ← visit edges [] [] g.entry (units.length + 1)
  require (order.length == units.length) "unreachable file"
  let ordered := order.filterMap fun p => all.find? (·.unit.file.path == p)
  let repeated := edges.filterMap fun e =>
    if !e.site.givens.isEmpty && (edges.countP (·.dest.file.path == e.dest.file.path)) > 1
      then some e.dest.file.path else none
  if !repeated.isEmpty then
    -- The effects flattener still requires a single unit per file.
    require instances "multiple parameterized instances"
    return ← separate g.entry ordered repeated
  return ordered.map fun s => { s with links := edges }

def symbol (s : Scope) (p : Path) : Check (Symbol × Ident × List Ident) := do
  let mut unit := s.unit
  let mut parts := p.segments
  let mut items := s.visible
  for _ in p.segments do
    let x :: y :: tail := parts | break
    let some e := s.links.find? (fun e => e.source == linkKey unit && e.alias == some x.text)
      | break
    unit := e.dest
    parts := y :: tail
    let opened := (s.links.filter (·.source == linkKey unit)).flatMap (·.opened)
    items := unit.symbols.filter (space ·.kind == .declaration) ++ opened
  let id :: tail := parts | throw "empty path"
  let some sym := find items id.text | throw ("unresolved name " ++ id.text)
  return (sym, { id with text := sym.target }, tail)

def path (s : Scope) (p : Path) (kinds : List Kind) : Check Path := do
  let (sym, id, tail) ← symbol s p
  match tail with
  | [] =>
    require (kinds.contains sym.kind) ("wrong declaration kind " ++ id.text)
    return ⟨[id], p.span⟩
  | [m] =>
    require (sym.kind == .ty) "invalid owner"
    if kinds.contains .fn && s.members.contains (id.text, m.text) then return ⟨[id,m], p.span⟩
    let some owner := s.types.canonical (.named id.text) | throw "cyclic type alias"
    let some c := s.types.constructors.find? fun x =>
      x.owner == some owner && x.key == m.text | throw ("unresolved member " ++ m.text)
    require (kinds.contains .ctor) "wrong constructor"
    if kinds.contains .fn then s.throughAlias owner c
    return ⟨[{ id with text := owner }, { m with text := c.target }], p.span⟩
  | _ => throw "invisible qualified name"

def typePath (s : Scope) (p : Path) : Check Path := do
  if let [id] := p.segments then
    -- Standing alone, `Self` is the type of the `impl` and never a declared `type Self`.
    if id.text == "Self" then
      require s.receiver.isSome "unbound Self"
      require (!s.imported id.text) "ambiguous type Self"
      return p
    if ← s.keepsType id.text then return p
  path s p [.ty]

/-- A bare `Some` or `None` outside a call stays as written, unless it is a constant. The
elaborator reads it by the type that its position really has, and a hint is not that type. -/
def keepsOption (s : Scope) (p : Path) : Bool := match p.segments with
  | [x] => optionCtor x.text && !s.hides x.text [.const]
  | _ => false

def valuePath (s : Scope) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if s.locals.contains x.text then return p
    if keepsOption s p then return p
    if optionCtor x.text then return ← path s p [.const]
    if let some q ← s.bareCtor p then return q
    if ["maps","always","leads_to","ranking","weakly_fair","strongly_fair","eventually",
        "enabled","steps_to","Ok","Err","one_of"].contains x.text &&
        (find s.visible x.text).isNone then return p
  path s p [.const,.ctor,.fn,.spec]

/-- In a pattern no constant hides a constructor. A bare `Some` or `None` needs a scrutinee that is
an `Option` or a variant with that constructor. -/
def ctorPath (s : Scope) (p : Path) : Check Path := do
  if let [x] := p.segments then
    if optionCtor x.text then
      let known := match s.expected with
        | .app "Option" _ => true
        | _ => (s.expectedCtor p).isSome
      require known "expected Option"
      return p
  if let some q ← s.bareCtor p then return q
  path s p [.ctor]

/-! ## The type that a position expects

A pinned hint has no tuples. Here a tuple type is a type of its own, named by how it is spelled, and
its components are its fields. Equal spellings have equal components. A hint only picks among
constructors of one name: the loader checks every type again, so a wrong one is refused there. -/

/-- As deep as the engine's parser lets a source nest. -/
def depth : Nat := 12000

def spell : Nat → TypeExpr → String
  | 0, _ => "?"
  | n + 1, .mk k _ => match k with
    | .path ⟨[x], _⟩ ts => x.text ++ "[" ++ String.intercalate ";" (ts.map (spell n)) ++ "]"
    | .tuple ts => "(" ++ String.intercalate ";" (ts.map (spell n)) ++ ")"
    | _ => "?"

def shape : Nat → TypeExpr → Hint
  | 0, _ => .unknown
  | n + 1, t => match t with
    | .mk (.path ⟨[x], _⟩ []) _ => .named x.text
    | .mk (.path ⟨[x], _⟩ [v]) _ | .mk (.path ⟨[x], _⟩ [_, v]) _ => .app x.text (shape n v)
    | .mk (.tuple _) _ => .named (spell depth t)
    | _ => .unknown

/-- The pinned `hint`, with tuples. -/
def hint (t : TypeExpr) : Hint := shape depth t

/-- Where the type of a component is kept. No field and no payload has such a name. -/
def part (i : Nat) : String := String.ofList (List.replicate (i + 1) '(')

/-- The components of every tuple inside a type. -/
def tuples : Nat → TypeExpr → List (String × String × Hint)
  | 0, _ => []
  | n + 1, .mk k pos => match k with
    | .path _ ts => ts.flatMap (tuples n)
    | .tuple ts =>
      ts.zipIdx.map (fun (t, i) => (spell depth (.mk k pos), part i, hint t)) ++ ts.flatMap (tuples n)
    | _ => []

/-- The scope, once a type is written in it. -/
def typed (s : Scope) (t : TypeExpr) : Scope :=
  { s with types := { s.types with fields := tuples depth t ++ s.types.fields } }

/-- The pinned `infer`, with the component of a tuple and the head of a sequence. -/
def infer (s : Scope) : Expr → Hint
  | .mk (.block (.mk [] tail _)) _ => infer s tail
  | .mk (.call (.mk (.path ⟨[x],_⟩) _) _) _ =>
    if s.locals.contains x.text then .unknown else s.types.field (.named x.text) "()"
  | .mk (.field b x) _ => s.types.field (infer s b) x.text
  | .mk (.index b _) _ => (infer s b).arg? "Map"
  | .mk (.component b i _) _ => s.types.field (infer s b) (part i)
  | .mk (.method r m []) _ => match m.text with
    | "head" => (infer s r).arg? "Seq"
    | "elements" => .app "Set" ((infer s r).arg? "Seq")
    | _ => .unknown
  | e => s.infer e

/-! ## Patterns -/

/-- Where a positional payload's types are kept. No field can have such a name. -/
def slot (i : Nat) : String := String.ofList (List.replicate (i + 1) '.')

/-- A pattern with its constructors renamed, and the scope of what it covers. `binding` holds for a
`let` and a binder. A named binding takes a struct apart. Every name binds, so a name that
some type has as a constructor is refused inside a tuple. In an arm or a `require let`, such a name is
a constructor. Its type is the one that the position expects, or it must be the only one. -/
def pattern : Nat → Scope → Pattern → Bool → Check (Pattern × Scope)
  | 0, _, _, _ => throw "depth"
  | n + 1, s, p, binding => do
    let .mk k span := p
    let inside := fun (env : Scope) (ty : Hint) (q : Pattern) => do
      let (q, next) ← pattern n (env.expecting ty) q binding
      pure (q, next.expecting s.expected)
    match k with
    | .wild | .bool _ | .int _ | .bitVec _ => return (p,s)
    | .path q =>
      if let [x] := q.segments then
        if binding || (!s.isCtor x.text && x.text.toList.head?.any Char.isLower) then
          return (p, s.bind x.text s.expected)
      return (.mk (.path (← ctorPath s q)) span,s)
    | .or alts =>
      let ps ← alts.mapM fun
        | .mk (.path q) pos => do pure (Pattern.mk (.path (← ctorPath s q)) pos)
        | _ => throw "unsupported alternative"
      return (.mk (.or ps) span, s)
    | .tuple ps =>
      let mut env := s
      let mut out := []
      for (q, i) in ps.zipIdx do
        if binding then
          match q with
          | .mk (.path ⟨[x],_⟩) _ => require (!s.isCtor x.text) ("ambiguous name " ++ x.text)
          | .mk .wild _ | .mk (.tuple _) _ => pure ()
          | _ => throw "unsupported destructuring"
        let (q, next) ← inside env (s.types.field s.expected (part i)) q
        out := q :: out
        env := next
      return (.mk (.tuple out.reverse) span, env)
    | .positional q ps =>
      if let [x] := q.segments then
        if x.text == "Some" then
          if let .app "Option" ty := s.expected then
            let [sub] := ps | throw "expected Some binding"
            if binding then
              let .mk (.path ⟨[v],_⟩) _ := sub | throw "expected Some binding"
              require (v.text.toList.head?.any Char.isLower) "expected Some binding"
            let (sub, env) ← inside s ty sub
            return (.mk (.positional q [sub]) span, env)
          -- A variant's own `Some`, whose payload only the declaration can say.
          let _ ← ctorPath s q
      require (!binding) "unsupported destructuring"
      let path ← ctorPath s q
      let [owner] := ((s.expectedCtor q).getD path).segments | throw "unsupported qualified pattern"
      let mut env := s
      let mut out := []
      for (sub, i) in ps.zipIdx do
        let (sub, next) ← inside env (s.types.field (.named owner.text) (slot i)) sub
        out := sub :: out
        env := next
      return (.mk (.positional path out.reverse) span, env)
    | .named q fs rest =>
      -- A struct binding names its type. A match arm or require let names a constructor.
      let path ← if binding then path s q [.ty] else ctorPath s q
      let [owner] := ((if binding then none else s.expectedCtor q).getD path).segments
        | throw "unsupported qualified pattern"
      distinct (fs.map (·.1.text)) "duplicate pattern field"
      let mut env := s
      let mut out := []
      for (id,sub) in fs do
        let some (_,_,ty) := s.types.fields.find? fun (n,k,_) => n == owner.text && k == id.text
          | throw "unknown pattern field"
        match sub with
        | none =>
          -- A shorthand ghost field binds the name without its leading #.
          let name := if binding && id.text.startsWith "#" then (id.text.drop 1).toString else id.text
          require (!s.isCtor name) ("ambiguous name " ++ name)
          env := env.bind name ty
          out := (id, none) :: out
        | some sub =>
          require (!binding) "nested pattern"
          let (sub, next) ← inside env ty sub
          out := (id, some sub) :: out
          env := next
      return (.mk (.named path out.reverse rest) span, env)

/-- The names that a pattern binds are distinct. -/
def destructure (s : Scope) (p : Pattern) (binding : Bool) : Check (Pattern × Scope) := do
  let (q, env) ← pattern depth s p binding
  distinct (env.locals.take (env.locals.length - s.locals.length)) "repeated binder"
  return (q, env)

/-! ## The walk

The pinned walk over the readers above. -/

def params (w : Walker) (s : Scope) (xs : List Param) : Check (List Param × Scope) := do
  let (ps, _) ← w.params s xs
  return (ps, ps.foldl (fun env (.mk x t _) => (typed env t).bind x.text (F0.Modules.paramHint t (hint t))) s)

def binders (w : Walker) (s : Scope) (bs : List Binder) : Check (List Binder × Scope) := do
  let mut env := s
  let mut out := []
  for .mk p d loc in bs do
    let dom ← match d with
      | .type t => Domain.type <$> w.ty env t
      | .in_ e => Domain.in_ <$> w.expr env e
    let ty := match dom with
      | .type t => hint t
      | .in_ e => (infer env e).arg? "Set"
    if let .type t := dom then env := typed env t
    let (pat, next) ← destructure (env.expecting ty) p true
    env := next.expecting s.expected
    out := Binder.mk pat dom loc :: out
  return (out.reverse, env)

def visitBlock (w : Walker) (s : Scope) : Block → Check Block
  | .mk stmts tail loc => do
    let mut env := s.expecting .unknown
    let mut out := []
    for st in stmts do
      match st with
      | .require e pos => out := Stmt.require (← w.expr env e) pos :: out
      | .let_ p t e pos =>
        let ty ← t.mapM (w.ty env)
        let rhs ← w.expr (env.expecting ((ty.map hint).getD .unknown)) e
        if let some t := ty then env := typed env t
        let (pat,next) ← destructure (env.expecting ((ty.map hint).getD (infer env rhs))) p true
        out := Stmt.let_ pat ty rhs pos :: out
        env := next.expecting .unknown
      | .requireLet p e pos =>
        let rhs ← w.expr env e
        let (pat,next) ← destructure (env.expecting (infer env rhs)) p false
        out := Stmt.requireLet pat rhs pos :: out
        env := next.expecting .unknown
    return .mk out.reverse (← w.expr (env.expecting s.expected) tail) loc

def visitType (w : Walker) (s : Scope) : TypeExpr → Check TypeExpr
  | .mk k loc => do
    let ty := w.ty s
    let kind ← match k with
      | .path p ts => do pure (TypeExprKind.path (← typePath s p) (← ts.mapM ty))
      | .range a b i => do pure (.range (← w.expr s a) (← w.expr s b) i)
      | .tuple xs => .tuple <$> xs.mapM ty
      | .fnType xs t => do pure (.fnType (← xs.mapM ty) (← ty t))
      | .anyTrait .. => throw "trait type"
    return .mk kind loc

/-- Like Spock's `needs_context`, a bare `None` or a constructor available
only through a used file can take its type from the other operand. -/
private def needsOwner (s : Scope) : Expr → Bool
  | .mk (.path ⟨[x], _⟩) _ =>
    !s.locals.contains x.text && (x.text == "None" ||
      (!s.visible.any (·.key == x.text) && s.isCtor x.text))
  | _ => false

def kind (w : Walker) (s : Scope) (k : ExprKind) : Check ExprKind := do
  let plain := s.expecting .unknown
  let ev := w.expr plain
  let args := fun (xs : List Arg) => xs.mapM fun | .mk i e => Arg.mk i <$> ev e
  match k with
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ => return k
  | .selfValue => require (s.locals.contains "self") "unbound self"; return k
  | .path p => return .path (← valuePath s p)
  | .tuple xs => return .tuple (← xs.zipIdx.mapM fun (x, i) =>
      w.expr (s.expecting (s.types.field s.expected (part i))) x)
  | .seq xs => return .seq (← xs.mapM ev)
  | .set xs => return .set (← xs.mapM (w.expr (s.expecting (s.expected.arg? "Set"))))
  | .map xs => return .map (← xs.mapM fun (a,b) => do pure (← ev a, ← ev b))
  | .setOf v bs f | .seqOf v bs f =>
    let (binds,env) ← binders w s bs
    let item := match k with
      | .setOf .. => s.expected.arg? "Set"
      | _ => s.expected.arg? "Seq"
    let value ← w.expr (env.expecting item) v
    let pred ← f.mapM (w.expr env)
    return match k with
      | .setOf .. => .setOf value binds pred
      | _ => .seqOf value binds pred
  | .mapOf a b bs =>
    let (binds,env) ← binders w s bs
    return .mapOf (← w.expr (env.expecting .unknown) a)
      (← w.expr (env.expecting (s.expected.arg? "Map")) b) binds
  | .struct p ts fields base =>
    let name ← match p.segments with
      | [x] => if x.text == "Self" then typePath s p else
          if optionCtor x.text && s.types.constructors.any (·.key == x.text) &&
              !s.visible.any (fun a => a.key == x.text && [Kind.ty].contains a.kind) then do
            s.noEntryType x.text
            pure p
          else
          if let some q ← s.bareCtor p [.ty] then pure q else path s p [.ty,.ctor]
      | _ => path s p [.ty,.ctor]
    let owner := match ((s.expectedCtor p).getD name).segments.getLast? with
      | some x => if x.text == "Self" then (s.receiver.map Hint.named).getD .unknown else .named x.text
      | none => Hint.unknown
    let fs ← fields.mapM fun (id, rhs) => do
      let value := rhs.getD (.mk (.path ⟨[id],id.span⟩) id.span)
      pure (id, some (← w.expr (s.expecting (s.types.field owner id.text)) value))
    return .struct name (← ts.mapM (w.ty s)) fs (← base.mapM ev)
  | .call f xs =>
    if let .mk (.path ⟨[x],_⟩) _ := f then
      -- Keep a history operator in call position. Its operands still need their own
      -- module scope, and V11Past checks the formula after linking.
      let history := match xs with
        | [.mk none _] => ["once", "historically", "previously", "weak_previously", "prev_distinct"].contains x.text
        | [.mk none _, .mk none _] => x.text == "since"
        | _ => false
      if history && !s.locals.contains x.text && (find s.visible x.text).isNone then
        return .call f (← args xs)
    if ← s.textCallee f then
      if let .mk (.path ⟨[x],_⟩) _ := f then
        if x.text == "Some" && !s.locals.contains x.text then
          let [.mk id arg] := xs | throw "Some arity"
          return .call f [.mk id (← w.expr (s.expecting (s.expected.arg? "Option")) arg)]
      return .call f (← args xs)
    let env ← s.calling f
    let f ← w.expr env f
    -- Positional slots belong to a constructor or a free function, never a shadowing local.
    let owner := match f with
      | .mk (.path ⟨[x], _⟩) _ =>
        if !env.locals.contains x.text then Hint.named x.text
        else .unknown
      | _ => .unknown
    return .call f (← xs.zipIdx.mapM fun (.mk i e, n) =>
      Arg.mk i <$> w.expr (s.expecting (s.types.field owner (slot n))) e)
  | .method r m xs =>
    if let .mk .selfValue _ := r then
      require (s.receiver.any fun owner => s.members.contains (owner,m.text)) ("unknown method " ++ m.text)
    let recv ← ev r
    if m.text == "update" then
      if let [.mk i key,.mk j value] := xs then
        let ty := (infer s recv).arg? "Map"
        return .method recv m [.mk i (← ev key),.mk j (← w.expr (s.expecting ty) value)]
    if m.text == "push" then
      if let [.mk i value] := xs then
        return .method recv m [.mk i (← w.expr (s.expecting ((infer s recv).arg? "Seq")) value)]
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
  | .try_ a => return .try_ (← ev a)
  | .binary op a b =>
    if (op matches .eq | .ne) && needsOwner s a && !needsOwner s b then
      let rhs ← ev b
      return .binary op (← w.expr (s.expecting (infer s rhs)) a) rhs
    let same := match op with
      | .union | .intersect | .sub | .concat => true
      | _ => false
    let lhs ← if same then w.expr s a else ev a
    let ty := match op with
      | .union | .intersect | .sub | .concat => s.expected
      | .eq | .ne => infer s lhs
      | .in_ => .app "Set" (infer s lhs)
      | _ => .unknown
    return .binary op lhs (← w.expr (s.expecting ty) b)
  | .range a b i => return .range (← ev a) (← ev b) i
  | .if_ c t f =>
    let other ← f.mapM (w.expr s)
    let branch := match s.expected, other with
      | .unknown, some rhs => s.expecting (infer s rhs)
      | _, _ => s
    return .if_ (← ev c) (← w.block branch t) other
  | .match_ a arms =>
    let scrutinee ← ev a
    let ys ← arms.mapM fun | .mk p b pos => do
      let (pat,env) ← destructure (s.expecting (infer s scrutinee)) p false
      pure (Arm.mk pat (← w.expr (env.expecting s.expected) b) pos)
    return .match_ scrutinee ys
  | .block b => return .block (← w.block s b)
  | .within k b@(.mk [] _ _) => return .within k (← w.block s b)
  | .quant q bs b =>
    let (binds,env) ← binders w s bs
    return .quant q binds (← w.block env b)
  | .any bs b =>
    let (binds,env) ← binders w s bs
    match b with
    | .arms xs => return .any binds (.arms (← xs.mapM (w.expr env)))
    | .block body => return .any binds (.block (← w.block env body))
  | .closure ps b =>
    let (params,env) ← params w s ps
    return .closure params (← w.expr env b)
  | .lambda .fn [.mk p@(.mk (.path ⟨[x], _⟩) _) t a] ret body =>
    let t ← t.mapM (w.ty s)
    let ret ← ret.mapM (w.ty s)
    let env := match t with
      | some ty => (typed s ty).bind x.text (hint ty)
      | none => s.bind x.text
    let body ← w.expr (env.expecting ((ret.map hint).getD .unknown)) body
    return .lambda .fn [.mk p t a] ret body
  | .genericPath .. | .hole | .guardedMatch .. | .within .. | .random .. | .lambda .. =>
    throw "unsupported expression"

def walker : Nat → Walker
  | 0 => ⟨fun _ _ => throw "depth", fun _ _ => throw "depth", fun _ _ => throw "depth"⟩
  | n+1 =>
    -- The level below is built only where it is used.
    ⟨fun s => fun | .mk k pos => (fun k' => .mk k' pos) <$> kind (walker n) s k,
     fun s t => visitType (walker n) s t, fun s b => visitBlock (walker n) s b⟩

def walk := walker depth

/-! ## One selected model -/

/-- The pinned table of types, with the types of positional payloads as well. -/
def collectTypes (all : List Scope) : Check Types := do
  let mut ts : Types := { names := F0.Modules.typeNames all }
  for s in all do
    s.plainOptions
    for e in s.imports do
      for arg in e.site.givens do
        if let .type x ty _ := arg then
          let dst := { s with unit := e.dest }
          let id ← dst.rename x .ty
          let ty ← walk.ty s ty
          ts := { ts with aliases := (id.text, hint ty) :: ts.aliases }
    -- What a declared type says about `owner`'s field `name`, and about the tuples in it.
    let field := fun (owner name : String) (t : TypeExpr) => do
      let t ← walk.ty s t
      pure ((owner, name, hint t) :: tuples depth t)
    let fields := fun (owner : String) (fs : List FieldDecl) =>
      List.flatten <$> fs.mapM fun f => field owner f.name.text f.ty
    for item in s.unit.file.ast.items do
      match item with
      | .type t =>
        let x ← s.rename t.name .ty
        match t.def_ with
        | .alias ty =>
          let ty ← walk.ty s ty
          ts := { ts with aliases := (x.text,hint ty) :: ts.aliases, fields := tuples depth ty ++ ts.fields }
        | .variant cs =>
          for c in cs do
            let id ← s.rename c.name .ctor
            -- Retain every owner, including those sharing a symbol in this file.
            let ctor := Symbol.mk c.name.text .ctor id.text (some x.text)
            ts := { ts with constructors := ctor :: ts.constructors }
            match c.payload with
            | .none => pure ()
            | .named fs => ts := { ts with fields := (← fields id.text fs) ++ ts.fields }
            | .positional xs =>
              let own ← xs.zipIdx.mapM fun (x, i) => field id.text (slot i) x
              ts := { ts with fields := own.flatten ++ ts.fields }
        | .atoms => pure ()
      | .struct st =>
        let x ← s.rename st.name .ty
        -- No field has an empty name. A struct without fields is a type of the entry as well.
        ts := { ts with fields := (x.text, "", .unknown) :: (← fields x.text st.fields) ++ ts.fields }
      | .fn f =>
        let id ← s.rename f.name .fn
        let args ← f.params.zipIdx.mapM fun (.mk _ t _, i) => field id.text (slot i) t
        -- No field or positional slot can be spelled like a call.
        let result ← field id.text "()" f.ret
        ts := { ts with fields := result ++ args.flatten ++ ts.fields }
      | .const c =>
        let x ← s.rename c.name .const
        let ty ← walk.ty s c.ty
        ts := { ts with consts := (x.text,hint ty) :: ts.consts, fields := tuples depth ty ++ ts.fields }
      | _ => pure ()
  return ts

def function (s : Scope) (f : FnItem) : Check FnItem := do
  require f.typeParams.isEmpty "generic function"
  let (params,env) ← params walk s f.params
  let env := if f.selfParam.isSome then env.bind "self" else env
  let name ← if s.receiver.isSome then pure f.name else s.rename f.name .fn
  let ret ← walk.ty s f.ret
  let body ← walk.block ((typed env ret).expecting (hint ret)) f.body
  return { f with name, params, ret, body }

def fieldDecls (s : Scope) (fs : List FieldDecl) : Check (List FieldDecl) :=
  fs.mapM fun f => do pure { f with ty := ← walk.ty s f.ty }

def ctorDecl (s : Scope) (c : CtorDecl) : Check CtorDecl := do
  let payload ← match c.payload with
    | .none => pure Payload.none
    | .positional ts => Payload.positional <$> ts.mapM (walk.ty s)
    | .named fs => Payload.named <$> fieldDecls s fs
  return { c with name := ← s.rename c.name .ctor, payload }

def setting (s : Scope) : ModelEntry → Check ModelEntry
  | .set k v pos => do
    -- The expectation keyword stays as written. Link only its argument.
    if k.text == "expect" then
      if let .mk (.path ⟨[x], _⟩) _ := v then
        if ["ok", "deadlock", "empty_init", "property", "invariant", "step_property"].contains x.text then return .set k v pos
      if let .mk (.call c [.mk none a]) loc := v then
        if let .mk (.path ⟨[op], _⟩) _ := c then
          if ["property", "invariant", "step_property"].contains op.text then
            return .set k (.mk (.call c [.mk none (← walk.expr s a)]) loc) pos
    if ["init","next"].contains k.text then
      let .mk (.path p) loc := v | throw "expected action path"
      return .set k (.mk (.path (← path s p [.fn])) loc) pos
    if k.text == "rankings" then
      -- In ranking cases, when introduces a guard and none denotes a level
      -- with no helper. Preserve these words while linking the actual paths.
      let scope := ["when", "none"].foldl (fun env word =>
        if (find s.visible word).isSome then env else env.bind word) s
      return .set k (← walk.expr scope v) pos
    if k.text == "symmetry" then
      let .mk (.seq xs) loc := v | throw "expected symmetry list"
      let values ← xs.mapM fun
        | .mk (.path p) atPos => do pure (Expr.mk (.path (← path s p [.ty])) atPos)
        | _ => throw "expected symmetry type"
      return .set k (.mk (.seq values) loc) pos
    return .set k (← walk.expr s v) pos
  | .const x e pos => do
    let id ← s.rename x .const
    let ty := (s.types.consts.lookup id.text).getD .unknown
    return .const id (← walk.expr (s.expecting ty) e) pos
  | .refines rs pos => do
    let refs ← rs.mapM fun r => do
      pure { r with spec := ← path s r.spec [.spec], map := ← path s r.map [.fn] }
    return .refines refs pos
  | .atoms x xs pos => do return .atoms (← s.rename x .ty) xs pos
  | .type .. | .spec .. => throw "unsupported binding"

/-- The v1.1 linker. It returns the pinned result: the flat graph, each spec with its file, and where
everything came from. -/
def resolve (g : Graph) (name : String) : Check Result := do
  let all ← scopes g (instances := true) (shared := true)
  let types ← collectTypes all
  let all := all.map fun s => { s with types }
  let some root := all.getLast? | throw "missing entry"
  let models := root.unit.file.ast.items.filterMap fun | .model m => some m | _ => none
  require (models.map (·.name.text) == g.models) "model index"
  let some model := models.find? (·.name.text == name) | throw "unknown model"
  let es ← inherited models model models.length
  let domains := es.filterMap fun | .atoms t xs _ => some (t.text,xs) | _ => none
  for (t,_) in domains do
    require (root.unit.file.ast.items.any fun
      | .type ⟨x,[],.atoms,_⟩ => x.text == t
      | _ => false) "invalid atom domain"
  let atoms := domains.flatMap fun (_,xs) => xs.map fun x => Symbol.mk x.text .const x.text none
  apart (root.visible ++ atoms) (·.key) (root.imports.filterMap (·.alias)) "ambiguous atom"
  let root := { root with visible := root.visible ++ atoms }
  let all := all.map fun s => if s.unit.file.path == g.entry then root else s
  let mut items : List (String × Item) := []
  let mut specs : List (String × SpecItem) := []
  let mut bindings : List (String × ModelEntry) := []
  let mut aliases : List (String × String × TypeExpr) := []
  for s in all do
    for e in s.imports do
      -- Givens belong to the particular import. A file can have several.
      let dst := { s with unit := e.dest }
      for arg in e.site.givens do
        match arg with
        | .const x value pos =>
          let id ← dst.rename x .const
          bindings := (e.source, .const id (← walk.expr s value) pos) :: bindings
        | .type x ty _ =>
          let id ← dst.rename x .ty
          aliases := (id.text, e.source, ← walk.ty s ty) :: aliases
  distinct (aliases.map (·.1)) "duplicate type argument"
  for s in all do
    let file := s.unit.file.path
    for i in s.unit.file.ast.items do
      match i with
      | .use _ | .model _ => pure ()
      | .spec spec =>
        distinct (spec.entries.map key) "duplicate spec setting"
        require (spec.entries.all fun e => ["init","next","fairness"].contains (key e)) "spec setting"
        require (["init","next"].all fun k => (spec.entries.map key).contains k) "missing spec setting"
        let spec := { spec with name := ← s.rename spec.name .spec,
                                entries := ← spec.entries.mapM (setting s) }
        specs := (file, spec) :: specs
      | .const c =>
        let id ← s.rename c.name .const
        if let some value := c.value then
          bindings := (file, .const id (← walk.expr s value) c.span) :: bindings
        items := (file, .const { c with name := id, ty := ← walk.ty s c.ty, value := none }) :: items
      | .type t =>
        let id ← s.rename t.name .ty
        let replacement := aliases.find? (·.1 == id.text)
        let body ← match t.def_, replacement with
          | .atoms, some (_,_,ty) => pure (TypeDef.alias ty)
          | _, some _ => throw "non-abstract type argument"
          | .atoms, none => do
            require (domains.any (·.1 == id.text)) "unbound abstract type"
            pure .atoms
          | .variant cs, none => TypeDef.variant <$> cs.mapM (ctorDecl s)
          | .alias ty, none => TypeDef.alias <$> walk.ty s ty
        items := (file, .type { t with name := id, def_ := body }) :: items
      | .struct st =>
        let st := { st with name := ← s.rename st.name .ty, fields := ← fieldDecls s st.fields }
        items := (file, .struct st) :: items
      | .impl b =>
        let ty ← s.rename b.ty .ty
        let env := { s with receiver := some ty.text }
        items := (file, .impl { b with ty, items := ← b.items.mapM (function env) }) :: items
      | .fn f => items := (file, .fn (← function s f)) :: items
      | _ => throw "unsupported declaration"
  let mut entries := bindings.reverse
  for e in es do
    match e with
    | .spec p _ =>
      require (!es.any fun x => ["init","next","fairness"].contains (key x)) "conflicting spec"
      let (sym,_,tail) ← symbol root p
      require (tail.isEmpty && sym.kind == .spec) "expected spec"
      let some (file,spec) := specs.find? (·.2.name.text == sym.target) | throw "unknown spec"
      entries := entries ++ spec.entries.map (file, ·)
    | _ => entries := entries ++ [(g.entry, ← setting root e)]
  distinct (entries.map fun e => key e.2) "duplicate binding"
  for (_,i) in items do
    if let .const c := i then
      require (entries.any fun (_,e) => key e == "const:" ++ c.name.text) "unbound constant"
  let flat := { model with base := none, entries := entries.map (·.2) }
  let out := items.reverse ++ [(g.entry, Item.model flat)]
  let unit := { root.unit.file with ast := ⟨out.map (·.2)⟩ }
  let graph := { g with files := [unit], models := [name], lowered := [] }
  return ⟨g, graph, out.map (·.1), entries.map (·.1), specs.reverse, aliases.reverse⟩

/-! ## Which linker decides -/

/-- Which linker decided, and what it said. -/
inductive Linked where
  | pinned (graph : Graph)
  | fallback (r : Result)

/-- The pinned linker decides whenever it can. -/
def link (g : Graph) (m : String) : Except String Linked :=
  match Frontend.Integrated.modules g m with
  | .ok graph => .ok (.pinned graph)
  | .error _ => match resolve g m with
    | .ok r => .ok (.fallback r)
    | .error e => .error ("modules: " ++ e)

def Linked.graph : Linked → Graph
  | .pinned graph => graph
  | .fallback r => r.graph

/-- What refinement requests are read against. Only a model that has some asks for it. -/
def Linked.result (g : Graph) (m : String) : Linked → Except String Result
  | .pinned _ => F0.Modules.resolve g m
  | .fallback r => .ok r

theorem link_prior {g m graph} (h : Frontend.Integrated.modules g m = .ok graph) :
    link g m = .ok (.pinned graph) := by
  simp only [link, h]

end F0.V11.Link
