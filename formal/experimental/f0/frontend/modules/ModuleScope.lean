import Surface.Syntax

namespace F0.Modules
open Surface

-- String.splitOnAux uses well-founded recursion in Lean 4.37. The same
-- transitions on raw UTF-8 positions reduce by structural recursion on fuel.
private def splitAux (s : String) : Nat → String.Pos.Raw → String.Pos.Raw →
    String.Pos.Raw → List String → List String
  | 0, _, _, _, _ => []
  | fuel+1, b, i, j, acc =>
    if i.atEnd s then (b.extract s i :: acc).reverse
    else if i.get s == j.get "::" then
      let next := i.next s
      let sep := j.next "::"
      if sep.atEnd "::" then
        splitAux s fuel next next 0 (b.extract s (next.unoffsetBy sep) :: acc)
      else splitAux s fuel b next sep acc
    else splitAux s fuel b ((i.unoffsetBy j).next s) 0 acc

-- A candidate start advances, or the first colon of a two-byte separator
-- matches. This measure also covers a partial separator at end of input.
private theorem splitAux_eq (s : String) (fuel : Nat) (b i j : String.Pos.Raw)
    (acc : List String)
    (h : 2 * (s.utf8ByteSize - (i.byteIdx - j.byteIdx)) + (1 - j.byteIdx) < fuel) :
    splitAux s fuel b i j acc = String.splitOnAux s "::" b i j acc := by
  induction fuel generalizing b i j acc with
  | zero => omega
  | succ n ih =>
    rw [splitAux, String.splitOnAux]
    split
    · rfl
    next more =>
      have hi : i.byteIdx < s.utf8ByteSize := by
        change ¬ decide (i.byteIdx ≥ s.utf8ByteSize) = true at more
        simpa using more
      have adv : i.byteIdx < (i.next s).byteIdx := String.Pos.Raw.lt_next s i
      split
      next eq =>
        dsimp only
        split
        · apply ih
          change 2 * (s.utf8ByteSize - ((i.next s).byteIdx - 0)) + (1 - 0) < n
          omega
        · apply ih
          have advSep : j.byteIdx < (j.next "::").byteIdx := String.Pos.Raw.lt_next "::" j
          have short : (j.next "::").byteIdx < 2 := by
            have noEnd : ¬ decide ((j.next "::").byteIdx ≥ 2) = true := by assumption
            simpa using noEnd
          have same : (i.next s).byteIdx - (j.next "::").byteIdx = i.byteIdx - j.byteIdx := by
            change i.byteIdx + (i.get s).utf8Size - (j.byteIdx + (j.get "::").utf8Size) = _
            rw [beq_iff_eq.mp eq, Nat.add_sub_add_right]
          rw [same]
          omega
      · apply ih
        have advStart : i.byteIdx - j.byteIdx < ((i.unoffsetBy j).next s).byteIdx :=
          String.Pos.Raw.lt_next s (i.unoffsetBy j)
        change 2 * (s.utf8ByteSize - (((i.unoffsetBy j).next s).byteIdx - 0)) + (1 - 0) < n
        omega

def moduleParts (s : String) : List String := splitAux s (2 * s.utf8ByteSize + 2) 0 0 0 []

theorem moduleParts_eq (s : String) : moduleParts s = s.splitOn "::" := by
  unfold moduleParts String.splitOn
  rw [ite_eq_right (by decide)]
  apply splitAux_eq
  change 2 * (s.utf8ByteSize - (0 - 0)) + (1 - 0) < _
  omega

def hasChar (s : String) (c : Char) := decide (c ∈ s.toList)

theorem hasChar_eq (s : String) (c : Char) : hasChar s c = s.contains c :=
  String.contains_char_eq.symm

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
  require (symbols.all fun x => !x.key.isEmpty && !hasChar x.key '#') "invalid declaration"
  distinct (symbols.map (·.key)) "duplicate declaration"
  require (members.eraseDups.length == members.length) "duplicate method"
  for (owner, _) in members do
    require (symbols.any fun s => s.kind == .ty && s.target == owner) "unknown impl owner"
  return ⟨file, symbols, members, uses⟩

/-- Spock reads a bare call of one of these names in a formula as a past or branching
operator, even if a function of the same name is in scope. -/
def historyAndBranchOperators : List String :=
  ["once", "historically", "previously", "weak_previously", "prev_distinct", "since", "possibly", "possibly_fair",
   "always_branch", "inevitably", "potentially_always", "possibly_next"]

/-- The names that Spock, a linker or the loader reads without a declaration. -/
def reserved : List String :=
  ["Self", "Bool", "Int", "Nat", "Rational", "Set", "Map", "Seq", "Option", "Result", "Temporal", "Fairness",
   "Char", "String", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f8", "f16", "f32", "f64",
   "None", "Some", "Ok", "Err", "maps", "enabled", "steps_to", "one_of", "always", "eventually",
   "leads_to", "weakly_fair", "strongly_fair", "almost_surely", "positively_all", "positively_exists"] ++
  historyAndBranchOperators

/-- Spock takes a renamed import back to its declared name, and only then looks for a constructor. A linker goes
by the new name. The two can differ if a constructor has the declared or new name, whatever is imported, or if the
declared or new name is reserved. Such an import is refused. -/
def renamed (units : List UnitInfo) (s : Symbol) (alias : Option Ident) : Check Symbol := do
  let some x := alias | return s
  require (x.text == s.key || !(reserved.contains s.key || reserved.contains x.text ||
    units.any (·.symbols.any fun c => c.kind == .ctor && (c.key == s.key || c.key == x.text))))
    ("renamed import " ++ x.text)
  return { s with key := x.text }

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
    renamed units s alias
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

-- Only propagate declaration identities. This is not a type checker. In
-- particular we never search all imports for a bare constructor spelling.
inductive Hint where
  | unknown
  | named (owner : String)
  | app (head : String) (arg : Hint)
  deriving Inhabited

/-- A function. No type has this name. -/
def Hint.function : Hint := .app "fn" .unknown

def Hint.arg? (h : Hint) (head : String) : Hint :=
  match h with
  | .app k arg => if k == head then arg else .unknown
  | _ => .unknown

def hint : TypeExpr → Hint
  | .mk (.path ⟨[x],_⟩ []) _ => .named x.text
  | .mk (.path ⟨[x],_⟩ [v]) _ => .app x.text (hint v)
  | .mk (.path ⟨[x],_⟩ [_,v]) _ => .app x.text (hint v)
  | .mk (.fnType ..) _ => .function
  | _ => .unknown

structure Types where
  aliases : List (String × Hint) := []
  fields : List (String × String × Hint) := []
  consts : List (String × Hint) := []
  constructors : List Symbol := []

def Types.owner (ts : Types) : Nat → Hint → Option String
  | fuel+1, .named x =>
    match ts.aliases.lookup x with
    | some value => ts.owner fuel value
    | none => some x
  | _, _ => none

def Types.canonical (ts : Types) (h : Hint) := ts.owner (ts.aliases.length+1) h

def Types.field (ts : Types) (h : Hint) (name : String) : Hint := Id.run do
  let some owner := ts.canonical h | return .unknown
  let some (_,_,v) := ts.fields.find? fun (x,k,_) => x == owner && k == name | return .unknown
  return v

/-- The first file is the entry. -/
def entryNames (units : List UnitInfo) : List String := (units.head?.map (·.symbols.map (·.key))).getD []

structure Scope where
  unit : UnitInfo
  imports : List Edge
  visible : List Symbol
  members : List (String × String)
  links : List Edge := []
  expected : Hint := .unknown
  types : Types := {}
  localTypes : List (String × Hint) := []
  locals : List String := []
  receiver : Option String := none
  /-- What the entry declares. These names stay as written in the linked file. -/
  entry : List String := []

def scope (units : List UnitInfo) (unit : UnitInfo) : Check Scope := do
  let imports ← unit.uses.mapM (edge units unit)
  let visible := unit.symbols ++ imports.flatMap (·.opened)
  distinct (visible.map (·.key) ++ imports.filterMap (·.alias)) "ambiguous import"
  return { unit, imports, visible, members := units.flatMap (·.members), entry := entryNames units }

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
      let parts := moduleParts m
      require (parts.all fun x => !x.isEmpty && !hasChar x '/' && !hasChar x '.') "invalid module"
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

/-- What a bare name can mean here. Atoms of the model are left out. -/
def Scope.declared (s : Scope) (x : String) : List Symbol :=
  (s.unit.symbols ++ s.imports.flatMap (·.opened)).filter (·.key == x)

/-- Spock calls a local only if it holds a function. Any other local does not hide a declaration in a call. The
linked file reads a callee that stays as written among the names of the entry. Is that the same declaration? -/
def Scope.sameCallee (s : Scope) (x : String) : Bool :=
  let ds := s.declared x
  if ds.isEmpty then !s.entry.contains x else ds.all (·.target == x)

/-- Qualification must not turn an operator into a call of an imported function,
even when a projection will omit the formula. Probability operators differ here:
Spock lets a nullary formula of the same name take precedence. -/
def Scope.callee (s : Scope) (x : String) : Check Unit := do
  require (!historyAndBranchOperators.contains x ||
    !s.visible.any (fun a => a.key == x && a.kind == .fn && a.target != x))
    ("ambiguous temporal operator " ++ x)
  -- A local that holds no function may still call a declaration.
  let held := match s.localTypes.lookup x with | some (.app "fn" _) => true | _ => false
  require (!s.locals.contains x || held || s.sameCallee x) ("ambiguous callee " ++ x)

/-- Spock takes a `Self` that a file imports to be the imported type, also inside an `impl`. -/
def Scope.ownSelf (s : Scope) : Check Unit :=
  require (!s.imports.any (·.opened.any (·.key == "Self"))) "ambiguous type Self"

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
    let some owner := s.types.canonical (.named id.text) | throw "cyclic type alias"
    let some c := s.types.constructors.find? fun x =>
      x.owner == some owner && x.key == m.text | throw ("unresolved member " ++ m.text)
    require (kinds.contains .ctor) "wrong constructor"
    -- An alias has no functions, and the path below has the type itself in front.
    require (!kinds.contains .fn || !s.members.contains (owner, c.target)) ("ambiguous member " ++ m.text)
    return ⟨[{ id with text := owner }, { m with text := c.target }], p.span⟩
  | _ => throw "invisible qualified name"

end F0.Modules
