import Surface.Syntax

namespace F0.Modules
open Surface

abbrev Check := Except String

def require (ok : Bool) (why : String) : Check Unit :=
  if ok then pure () else throw why

def distinct (names : List String) (why : String) : Check Unit :=
  require (names.eraseDups.length == names.length) why

inductive Kind where
  | ty | ctor | fn | const | spec | model
  deriving BEq

structure Symbol where
  key : String
  kind : Kind
  target : String
  owner : Option String := none

structure UnitInfo where
  file : SourceFile
  symbols : List Symbol
  members : List (String × String)
  uses : List UseItem

def describe (file : SourceFile) (entry : Bool) : Check UnitInfo := do
  let qualify := fun (x : String) => if entry then x else file.path ++ "#" ++ x
  let mut symbols := []
  let mut members := []
  let mut uses := []
  for i in file.ast.items do
    let add := fun (x : Ident) (k : Kind) => Symbol.mk x.text k (qualify x.text) none
    match i with
    | .use u => uses := uses ++ [u]
    | .type t =>
      require t.typeParams.isEmpty "generic type"
      symbols := add t.name .ty :: symbols
      if let .variant cs := t.def_ then
        for c in cs do
          symbols := { add c.name .ctor with owner := some (qualify t.name.text) } :: symbols
    | .struct s =>
      require (s.typeParams.isEmpty && s.derived.isEmpty) "generic or derived struct"
      distinct (s.fields.map (·.name.text)) "duplicate field"
      symbols := add s.name .ty :: symbols
    | .impl b =>
      require (b.traitPath.isNone && b.typeParams.isEmpty && b.tyArgs.isEmpty &&
        b.traitArgs.isEmpty && b.bounds.isEmpty) "trait or generic impl"
      members := members ++ b.items.map fun f => (qualify b.ty.text, f.name.text)
    | .const c => symbols := add c.name .const :: symbols
    | .fn f => symbols := add f.name .fn :: symbols
    | .spec s => symbols := add s.name .spec :: symbols
    | .model m => symbols := add m.name .model :: symbols
    | .test _ | .trait _ | .interface _ => throw "unsupported declaration"
  require (symbols.all fun x => !x.key.isEmpty && !x.key.contains '#') "invalid declaration"
  distinct (symbols.map (·.key)) "duplicate declaration"
  require (members.eraseDups.length == members.length) "duplicate method"
  for (owner, _) in members do
    require (symbols.any fun s => s.kind == .ty && s.target == owner) "unknown impl owner"
  return ⟨file, symbols, members, uses⟩

structure Edge where
  source : String
  dest : UnitInfo
  site : UseItem
  alias : Option String
  opened : List Symbol

def edge (units : List UnitInfo) (src : UnitInfo) (u : UseItem) : Check Edge := do
  let dirs := u.module.dirs.map (·.text)
  let leaf := u.module.file.text
  let lookup := fun xs => units.find? (·.file.module == some (String.intercalate "::" xs))
  let mk := fun dst alias opened => Edge.mk src.file.path dst u alias opened
  let select := fun (dst : UnitInfo) (x : String) (alias : Option Ident) => do
    let some s := dst.symbols.find? (·.key == x) | throw "unresolved import name"
    require (s.kind != .model) "private model"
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
      | _ => pure (dst.symbols.filter (·.kind != .model))
    return mk dst none opened

structure Scope where
  unit : UnitInfo
  imports : List Edge
  visible : List Symbol
  members : List (String × String)
  links : List Edge := []
  locals : List String := []
  receiver : Option String := none

def scope (units : List UnitInfo) (unit : UnitInfo) : Check Scope := do
  let imports ← unit.uses.mapM (edge units unit)
  let visible := unit.symbols ++ imports.flatMap (·.opened)
  distinct (visible.map (·.key) ++ imports.filterMap (·.alias)) "ambiguous import"
  return { unit, imports, visible, members := units.flatMap (·.members) }

-- Visiting the active stack separately from completed files permits diamonds.
def visit (edges : List Edge) (stack done : List String) (file : String) :
    Nat → Check (List String)
  | 0 => throw "cyclic import"
  | n+1 => do
    require (!stack.contains file) "cyclic import"
    if done.contains file then return done
    let seen ← (edges.filter (·.source == file)).foldlM (fun acc e =>
      visit edges (file :: stack) acc e.dest.file.path n) done
    return seen ++ [file]

def scopes (g : Graph) : Check (List Scope) := do
  let first :: _ := g.files | throw "no entry"
  require (first.path == g.entry) "wrong entry"
  distinct (g.files.map (·.path)) "duplicate file"
  distinct (g.files.filterMap (·.module)) "ambiguous module"
  for f in g.files do
    if f.path != g.entry then
      let some m := f.module | throw "missing module"
      let parts := m.splitOn "::"
      require (parts.all fun x => !x.isEmpty && !x.contains '/' && !x.contains '.') "invalid module"
      require (f.path == g.root ++ "/" ++ String.intercalate "/" parts ++ ".spock") "module path"
  let units ← g.files.mapM fun f => describe f (f.path == g.entry)
  distinct ((units.flatMap (·.symbols)).map (·.target)) "canonical name collision"
  let all ← units.mapM (scope units)
  let edges := all.flatMap (·.imports)
  let order ← visit edges [] [] g.entry (units.length + 1)
  require (order.length == units.length) "unreachable file"
  for e in edges do
    if !e.site.givens.isEmpty then
      require ((edges.filter (·.dest.file.path == e.dest.file.path)).length == 1)
        "multiple parameterized instances"
  let ordered := order.filterMap fun p => all.find? (·.unit.file.path == p)
  return ordered.map fun s => { s with links := edges }

def Scope.symbol (s : Scope) (p : Path) : Check (Symbol × Ident × List Ident) := do
  let mut unit := s.unit
  let mut parts := p.segments
  let mut items := s.visible
  for _ in p.segments do
    let x :: y :: tail := parts | break
    let some e := s.links.find? (fun e => e.source == unit.file.path && e.alias == some x.text)
      | break
    unit := e.dest
    parts := y :: tail
    let opened := (s.links.filter (·.source == unit.file.path)).flatMap (·.opened)
    items := unit.symbols.filter (·.kind != .model) ++ opened
  let id :: tail := parts | throw "empty path"
  let some sym := items.find? (·.key == id.text) | throw ("unresolved name " ++ id.text)
  return (sym, { id with text := sym.target }, tail)

def Scope.path (s : Scope) (p : Path) (kinds : List Kind) : Check Path := do
  let (sym, id, tail) ← s.symbol p
  match tail with
  | [] =>
    require (kinds.contains sym.kind) ("wrong declaration kind " ++ id.text)
    return ⟨[id], p.span⟩
  | [m] =>
    require (sym.kind == .ty) "invalid owner"
    if kinds.contains .fn && s.members.contains (id.text, m.text) then return ⟨[id,m], p.span⟩
    let owners := s.unit :: s.links.map (·.dest)
    let some c := (owners.flatMap (·.symbols)).find? fun x =>
      x.owner == some id.text && x.key == m.text | throw ("unresolved member " ++ m.text)
    require (kinds.contains .ctor) "wrong constructor"
    return ⟨[id, { m with text := c.target }], p.span⟩
  | _ => throw "invisible qualified name"

end F0.Modules
