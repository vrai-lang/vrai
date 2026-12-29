import V11Constrain

/-!
# Generic functions and closures

The reader has no meaning for a function with type parameters, nor for a closure that is a value. This file gives both
one, for the declarations of one file. `specialize` gives an ordinary graph, and `readC` reads it as it reads any other. It
follows the Rust front end (`generics.rs`, `defunc.rs` and `hofs.rs`), or is stricter:

- a call of a generic function gets a function of its own for each list of concrete types. The types are written
  at the call, or come from the wanted result and the arguments, closures last;
- a closure becomes a constructor that holds the locals it reads. For each type of function there is one variant
  and one function that applies it, with an arm for each closure of the source;
- `all` and `any` quantify over set elements or sequence indices. Like `map` and `fold` on a sequence, they
  read the receiver once before the callback;
- a callback of a method of `Option` or `Result` stays where it is. The reader applies it in place.

No source can write the names that this file makes: each has a `?` or a `<`. What has no reading here is refused,
with a reason. A refusal is no verdict.
-/

namespace F0.V11.Specialize
open Surface

abbrev Check := Except String

def ensure (ok : Bool) (why : String) : Check Unit := if ok then .ok () else .error why

/-- The limits of the Rust front end: how many copies one function may have, and how large the types of one copy. -/
def maxInstances : Nat := 128
def maxNodes : Nat := 256

/-! ## Walking a tree

One function lists the parts of a node. There is no default case, so a new constructor cannot be passed over. -/

inductive Node where
  | type (t : TypeExpr)
  | expr (e : Expr)
  | localClosure (e : Expr)
  | pattern (p : Pattern)

def ofArg : Arg → Node
  | .mk _ e => .expr e

def ofBinder : Binder → List Node
  | .mk p (.in_ e) _ => [.pattern p, .expr e]
  | .mk p (.type t) _ => [.pattern p, .type t]

def ofStmt : Stmt → List Node
  | .let_ p none e@(.mk (.lambda .fn ..) _) _
  | .let_ p none e@(.mk (.closure ..) _) _ => [.pattern p, .localClosure e]
  | .let_ p t e _ => .pattern p :: t.toList.map .type ++ [.expr e]
  | .require e _ => [.expr e]
  | .requireLet p e _ => [.pattern p, .expr e]

def ofBlock : Block → List Node
  | .mk ss e _ => ss.flatMap ofStmt ++ [.expr e]

def ofArm : Arm → List Node
  | .mk p e _ => [.pattern p, .expr e]

def ofParam : Param → Node
  | .mk _ t _ => .type t

def parts : Node → List Node
  | .type (.mk k _) => match k with
    | .path _ ts | .anyTrait _ ts | .tuple ts => ts.map .type
    | .fnType ts t => ts.map .type ++ [.type t]
    | .range a b _ => [.expr a, .expr b]
  | .pattern (.mk k _) => match k with
    | .wild | .path _ | .int _ | .bitVec _ | .bool _ => []
    | .positional _ ps | .tuple ps | .or ps => ps.map .pattern
    | .named _ fs _ => fs.filterMap fun (_, p) => p.map .pattern
  | .expr (.mk k _) | .localClosure (.mk k _) => match k with
    | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .path _ | .selfValue
    | .hole => []
    | .genericPath _ ts _ => ts.map .type
    | .tuple xs | .set xs | .seq xs => xs.map .expr
    | .setOf v bs f | .seqOf v bs f => .expr v :: bs.flatMap ofBinder ++ f.toList.map .expr
    | .map xs => xs.flatMap fun (a, b) => [.expr a, .expr b]
    | .mapOf a b bs => .expr a :: .expr b :: bs.flatMap ofBinder
    | .struct _ ts fs base => ts.map .type ++ fs.filterMap (fun (_, e) => e.map .expr) ++
        base.toList.map .expr
    | .call f xs => .expr f :: xs.map ofArg
    | .method r _ xs => .expr r :: xs.map ofArg
    | .field e _ | .component e _ _ | .unary _ e | .try_ e => [.expr e]
    | .index a b | .binary _ a b | .range a b _ => [.expr a, .expr b]
    | .if_ c t e => .expr c :: ofBlock t ++ e.toList.map .expr
    | .match_ e as => .expr e :: as.flatMap ofArm
    | .guardedMatch e as => .expr e :: as.flatMap fun (a, g) => ofArm a ++ g.toList.map .expr
    | .block b | .within _ b => ofBlock b
    | .quant _ bs b | .any bs (.block b) => bs.flatMap ofBinder ++ ofBlock b
    | .any bs (.arms es) => bs.flatMap ofBinder ++ es.map .expr
    | .random _ e b => .expr e :: ofBlock b
    | .closure ps e => ps.map ofParam ++ [.expr e]
    | .lambda _ ps t e => ps.flatMap (fun | .mk p t _ => .pattern p :: t.toList.map .type) ++
        t.toList.map .type ++ [.expr e]

def texts (p : Path) : List String := p.segments.map (·.text)

/-- The names that a node itself writes. A field without a value is a name as well. -/
def names : Node → List String
  | .type (.mk k _) => match k with
    | .path p _ | .anyTrait p _ => texts p
    | .fnType .. | .tuple _ | .range .. => []
  | .pattern (.mk k _) => match k with
    | .path p | .positional p _ => texts p
    | .named p fs _ => texts p ++ fs.filterMap fun (x, q) => if q.isNone then some x.text else none
    | .wild | .int _ | .bitVec _ | .bool _ | .tuple _ | .or _ => []
  | .expr (.mk k _) | .localClosure (.mk k _) => match k with
    | .path p => texts p
    | .genericPath p _ x => texts p ++ x.toList.map (·.text)
    | .struct p _ fs _ => texts p ++ fs.filterMap fun (x, e) => if e.isNone then some x.text else none
    | .selfValue => ["self"]
    | .random x _ _ => [x.text]
    | .closure ps _ => ps.map fun | .mk x _ _ => x.text
    | _ => []

/-- The rule holds of the node and of everything inside it. Too deep a tree is refused. -/
def every (rule : Node → Bool) : Nat → Node → Bool
  | 0, _ => false
  | n + 1, x => rule x && (parts x).all (every rule n)

def allNames : Nat → Node → List String
  | 0, _ => []
  | n + 1, x => names x ++ (parts x).flatMap (allNames n)

def deep : Nat := depth

/-- What a source can write. -/
def written (x : String) : Bool := x.toList.all fun c => c != '?' && c != '<'

/-! ## What needs this file -/

/-- The functions of the file outside any `impl`: those with type parameters, and the names of the others. -/
structure Free where
  generics : List FnItem
  plain : List String
  /-- The plain functions whose calls need a first-order copy. -/
  higher : List FnItem

def Free.generic? (w : Free) (x : String) : Option FnItem := w.generics.find? (·.name.text == x)

def Free.higher? (w : Free) (x : String) : Option FnItem := w.higher.find? (·.name.text == x)

def hofs : List String := ["map", "all", "any", "fold"]

def Free.declares (w : Free) (x : String) : Bool := w.plain.contains x || (w.generic? x).isSome

/-- The node names no generic function. The name counts even if a local hides it: then the walk below finds the
local, and changes nothing. -/
def Free.unnamed (w : Free) : Node → Bool
  | .expr (.mk (.genericPath ..) _) => false
  | .expr (.mk (.path ⟨[x], _⟩) _) => (w.generic? x.text).isNone
  | _ => true

/-- This file has nothing to do at the node: it is no generic call, and no collection method with a callback.
Any other closure is for the reader. It has a meaning for those in temporal formulas and for the callbacks of `Option` and
`Result`, and refuses the rest. -/
def Free.first (w : Free) (x : Node) : Bool := w.unnamed x && match x with
  | .localClosure _ => false
  | .expr (.mk (.call (.mk (.path ⟨[f], _⟩) _) _) _) => (w.higher? f.text).isNone
  | .expr (.mk (.method _ m xs) _) => !hofs.contains m.text || !xs.any fun
    | .mk _ (.mk (.closure ..) _) | .mk _ (.mk (.lambda ..) _) => true
    | .mk _ (.mk (.path ⟨[x], _⟩) _) => w.declares x.text
    | _ => false
  | _ => true

/-- The function gives a formula, and no value of a step. The claim lists such an entry as not read. -/
def temporal (f : FnItem) : Bool := match f.ret with
  | .mk (.path ⟨[x], _⟩ []) _ => x.text == "Temporal" || x.text == "Fairness"
  | _ => false

def ofFn (f : FnItem) : List Node := f.params.map ofParam ++ .type f.ret :: ofBlock f.body

/-- The function stays as it is. -/
def Free.plainFn (w : Free) (f : FnItem) : Bool :=
  f.typeParams.isEmpty && (ofFn f).all (every (if temporal f then w.unnamed else w.first) deep)

def ofDecls (fs : List FieldDecl) : List Node := fs.map (.type ·.ty)

def ofEntry : ModelEntry → List Node
  | .const _ e _ | .set _ e _ => [.expr e]
  | .type _ ts t _ => .type t :: ts.map .type
  | .atoms .. | .spec .. | .refines .. => []

/-- The nodes of a declaration that is no function. -/
def ofItem : Item → List Node
  | .const c => .type c.ty :: c.value.toList.map .expr
  | .type t => match t.def_ with
    | .atoms => []
    | .alias t => [.type t]
    | .variant cs => cs.flatMap fun c => match c.payload with
      | .none => []
      | .positional ts => ts.map .type
      | .named fs => ofDecls fs
  | .struct s => ofDecls s.fields ++ s.derived.flatMap ofFn
  | .model m => m.entries.flatMap ofEntry
  | .spec s => s.entries.flatMap ofEntry
  | .impl i => i.items.flatMap ofFn
  | .fn f => ofFn f
  | .trait t => t.items.flatMap (fun m => .type m.ret :: m.params.map ofParam) ++ t.laws.flatMap ofFn
  | .interface i => i.ops.flatMap fun m => .type m.ret :: m.params.map ofParam
  | .test _ | .use _ => []

def returnsCallback (f : FnItem) : Bool :=
  match f.ret with | .mk (.fnType ..) _ => true | _ => false

def freeOf (items : List Item) : Free :=
  let fs := items.filterMap fun | .fn f => some f | _ => none
  let plain := fs.filter (·.typeParams.isEmpty)
  let higher := plain.filter fun f => f.kind == .fn && !f.isSpec && f.selfParam.isNone &&
    (returnsCallback f || f.params.any fun | .mk _ (.mk (.fnType ..) _) _ => true | _ => false)
  ⟨fs.filter (!·.typeParams.isEmpty), plain.map (·.name.text), higher⟩

def Free.plainItem (w : Free) : Item → Bool
  | .fn f => w.plainFn f
  | .impl i => i.items.all w.plainFn
  | i => (ofItem i).all (every w.first deep)

/-- There is nothing to do in the file. -/
def plainFile (f : SourceFile) : Bool := f.ast.items.all (freeOf f.ast.items).plainItem

/-! ## Making source -/

section
variable (s : Span)

def ident (x : String) : Ident := ⟨x, s⟩
def path (x : String) : Path := ⟨[⟨x, s⟩], s⟩
def var (x : String) : Expr := .mk (.path (path s x)) s
def int (z : Int) : Expr := .mk (.int z) s
def call (f : String) (xs : List Expr) : Expr := .mk (.call (var s f) (xs.map (.mk none))) s
def len (e : Expr) : Expr := .mk (.method e (ident s "len") []) s
def bind (x : String) : Pattern := .mk (.path (path s x)) s
def let_ (x : String) (e : Expr) : Stmt := .let_ (bind s x) none e s
def block (ss : List Stmt) (e : Expr) : Expr := .mk (.block (.mk ss e s)) s
def binary (o : BinaryOp) (a b : Expr) : Expr := .mk (.binary o a b) s
def app (x : String) (ts : List TypeExpr) : TypeExpr := .mk (.path (path s x) ts) s

/-- A type, spelled out. A type that nothing decides has no spelling. -/
def quote (env : Env) : Nat → Ty → Check TypeExpr
  | 0, _ => throw "too deep a type"
  | n + 1, t => match t with
    | .never => throw "a type that nothing decides"
    | .bool => pure (app s "Bool" [])
    | .int => pure (app s "Int" [])
    | .nat => pure (app s "Nat" [])
    -- A generated annotation would resolve to the record on the second read.
    | .rat => if env.ownRational then throw "shadowed Rational type" else pure (app s "Rational" [])
    -- The generated annotation would resolve to the alias on the second read.
    | .char => if env.ownChar then throw "shadowed Char type" else pure (app s "Char" [])
    | .text => pure (app s "String" [])
    | .bits sg w => pure (app s ((if sg then "i" else "u") ++ toString w) [])
    | .float w => pure (app s ("f" ++ toString w) [])
    | .range a b => pure (.mk (.range (int s a) (int s b) true) s)
    | .data i => match nth env.decls i with
      | some (x, _) => pure (app s x [])
      | none => throw "an unknown type"
    | .opt t => do pure (app s "Option" [← quote env n t])
    | .set t => do pure (app s "Set" [← quote env n t])
    | .seq t => do pure (app s "Seq" [← quote env n t])
    | .res t e => do pure (app s "Result" [← quote env n t, ← quote env n e])
    | .map k v => do pure (app s "Map" [← quote env n k, ← quote env n v])
    | .tuple ts => do pure (.mk (.tuple (← ts.mapM (quote env n))) s)

end

/-- The name of a type in Rust's messages, and in the name of a copy. -/
def spell (env : Env) : Nat → Ty → String
  | 0, _ => "?"
  | n + 1, t => match t with
    | .never => "?"
    | .bool => "Bool"
    | .int => "Int"
    | .nat => "Nat"
    | .rat => "Rational"
    | .char => "Char"
    | .text => "String"
    | .bits sg w => (if sg then "i" else "u") ++ toString w
    | .float w => "f" ++ toString w
    | .range a b => toString a ++ "..=" ++ toString b
    | .data i => match nth env.decls i with | some (x, _) => x | none => "?"
    | .opt t => "Option<" ++ spell env n t ++ ">"
    | .set t => "Set<" ++ spell env n t ++ ">"
    | .seq t => "Seq<" ++ spell env n t ++ ">"
    | .res t e => "Result<" ++ spell env n t ++ ", " ++ spell env n e ++ ">"
    | .map k v => "Map<" ++ spell env n k ++ ", " ++ spell env n v ++ ">"
    | .tuple ts => "(" ++ String.intercalate ", " (ts.map (spell env n)) ++ ")"

/-! ## The limits -/

/-- `ty_node_count`: what is left of the budget after one type. A named type also costs a sixteenth of its name. -/
def spend (env : Env) : Nat → Nat → Ty → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | n + 1, left + 1, t => match t with
    | .tuple ts => ts.foldl (spend env n) left
    | .set t | .seq t => spend env n left t
    | .map k v => spend env n (spend env n left k) v
    | .data _ | .opt _ | .res _ _ => left - (spell env deep t).length / 16
    | _ => left

/-- `check_mono_limits`, for a copy that does not exist yet. -/
def withinLimits (env : Env) (copies : Nat) (args : List Ty) : Bool :=
  Nat.blt copies maxInstances && !Nat.beq (args.foldl (spend env maxNodes) maxNodes) 0

/-! ## The state of the walk -/

/-- One closure, or one function taken as a value: the constructor, the locals it holds, and its arm. -/
structure Site where
  ctor : String
  held : List (String × Ty)
  arm : Expr
  /-- Owner and name of a referenced function. Free functions have the empty owner. -/
  function : Option (String × String) := none

/-- A type of function, with everything that is one. `place` is where its variant is among the types. -/
structure FnType where
  params : List Ty
  ret : Ty
  place : Nat
  sites : List Site := []

/-- A copy of a generic function. -/
structure Instance where
  function : String
  args : List Ty
  name : String

/-- A copy whose body is still to be read. -/
structure Pending where
  item : FnItem
  subst : List (String × TypeExpr)

structure Fold where
  fn : Nat
  elem : Ty
  acc : Ty

structure Gen where
  env : Env
  fnTypes : List FnType := []
  instances : List Instance := []
  pending : List Pending := []
  folds : List Fold := []

abbrev T := StateT Gen Check

def check {α} : Check α → T α
  | .ok a => pure a
  | .error e => throw e

/-- The place of the first element with the property. -/
def placeOf {α} (p : α → Bool) (xs : List α) : Option Nat := (xs.zipIdx.find? (p ·.1)).map (·.2)

def need (ok : Bool) (why : String) : T Unit := if ok then pure () else throw why

def variantName (k : Nat) : String := "Fn?" ++ toString k
def applyName (k : Nat) : String := "apply?" ++ toString k
def foldName (k : Nat) : String := "fold?" ++ toString k
def closureName (k j : Nat) : String := "Closure?" ++ toString k ++ "?" ++ toString j
def paramName (i : Nat) : String := "p?" ++ toString i
def heldName (i : Nat) : String := "c?" ++ toString i
/-- `self` inside a closure. The function that applies the closure has no receiver. -/
def selfName : String := "self?"

/-- Where the walk is: whose `Self` it is, and what the type parameters stand for. -/
structure Ctx where
  free : Free
  owner : String := ""
  subst : List (String × TypeExpr) := []

def gapText : SourceSem.Gap → String
  | .fuel => "fuel"
  | .construct why _ => why
  | .name x => "unknown name " ++ x
  | .frame why => why

def lift {α} (what : String) : M α → T α
  | .ok a => pure a
  | .error g => throw (what ++ ": " ++ gapText g)

def Ctx.env (c : Ctx) : T Env := do return { (← get).env with owner := c.owner }

/-- The type of an expression that is already first-order. -/
def Ctx.infer (c : Ctx) (ls : Locals) (hint : Option Ty) (e : Expr) : T Ty := do
  let (_, t) ← lift "untyped" ((elaborator elabFuel (← c.env)).inf ls hint e)
  return t

def substType (subst : List (String × TypeExpr)) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | n + 1, .mk k s =>
    let go := substType subst n
    match k with
    | .path ⟨[x], a⟩ [] => match lookup x.text subst with
      | some t => t
      | none => .mk (.path ⟨[x], a⟩ []) s
    | .path p ts => .mk (.path p (ts.map go)) s
    | .tuple ts => .mk (.tuple (ts.map go)) s
    | .fnType ts t => .mk (.fnType (ts.map go) (go t)) s
    | k => .mk k s

def Ctx.type (c : Ctx) (t : TypeExpr) : TypeExpr := match c.subst with
  | [] => t
  | σ => substType σ deep t

/-- A type as the source writes it, where a type parameter means what it stands for. -/
def Ctx.known (c : Ctx) (t : TypeExpr) : T Ty := do lift "type" (typeOf (← c.env) depth (c.type t))

def fnAt (g : Gen) : Ty → Option Nat
  | .data i => (g.fnTypes.zipIdx.find? fun (f, _) => Nat.beq f.place i).map (·.2)
  | _ => none

def sameTys (as bs : List Ty) : Bool :=
  Nat.beq as.length bs.length && (as.zip bs).all fun (a, b) => sameTy depth a b

def ctorDecl (env : Env) (s : Span) (c : Site) : Check CtorDecl := do
  let payload ← match c.held with
    | [] => pure Payload.none
    | xs => .positional <$> xs.mapM fun (_, t) => quote s env deep t
  return ⟨ident s c.ctor, payload, s⟩

def param (s : Span) (x : String) (t : TypeExpr) : Param := .mk (ident s x) t s

def function (s : Span) (name : String) (params : List Param) (ret : TypeExpr) (body : Expr) : FnItem :=
  { isSpec := false, kind := .fn, name := ident s name, selfParam := none, params, ret, body := .mk [] body s
    span := s }

def FnType.apply (f : FnType) (env : Env) (s : Span) (k : Nat) : Check FnItem := do
  let ps ← f.params.zipIdx.mapM fun (t, i) => do return param s (paramName i) (← quote s env deep t)
  let arms := f.sites.map fun c =>
    let held := (List.range c.held.length).map fun i => bind s (heldName i)
    Arm.mk (.mk (if held.isEmpty then .path (path s c.ctor) else .positional (path s c.ctor) held) s) c.arm s
  return function s (applyName k) (param s "f?" (app s (variantName k) []) :: ps) (← quote s env deep f.ret)
    (.mk (.match_ (var s "f?") arms) s)

/-- `intern_fn_type`: the variant of a type of function, made at its first use. -/
def intern (s : Span) (params : List Ty) (ret : Ty) : T Nat := do
  let g ← get
  match placeOf (fun f : FnType => sameTys (ret :: params) (f.ret :: f.params)) g.fnTypes with
  | some k => return k
  | none => do
    let k := g.fnTypes.length
    let f : FnType := { params, ret, place := g.env.decls.length }
    let env := { g.env with decls := g.env.decls ++ [(variantName k, .variant [])] }
    let item ← f.apply env s k
    set { g with fnTypes := g.fnTypes ++ [f], env := { env with funcs := env.funcs ++ [(⟨"", item⟩ : Callable)] } }
    return k

/-- A new constructor of a type of function. -/
def register (s : Span) (k : Nat) (site : Site) : T Unit := do
  let g ← get
  let some f := nth g.fnTypes k | throw "an unknown type of function"
  let f := { f with sites := f.sites ++ [site] }
  let ctors ← check (f.sites.mapM (ctorDecl g.env s))
  set { g with
    fnTypes := g.fnTypes.set k f
    env := { g.env with decls := g.env.decls.set f.place (variantName k, .variant ctors) } }

/-! ## Copies of a generic function -/

/-- A callback in the signature of a copy becomes a closure variant. -/
def Ctx.paramType (c : Ctx) (t : TypeExpr) : T TypeExpr := match t with
  | .mk (.fnType ps r) s => do
    let k ← intern s (← ps.mapM c.known) (← c.known r)
    return app s (variantName k) []
  | t => do
    let _ ← c.known t
    return c.type t

/-- `instantiate_generic_fn`: the copy for these types. Its signature is known before its body is read, so a
call of the same copy from the body finds it. -/
def instantiate (free : Free) (f : FnItem) (args : List Ty) (s : Span) : T FnItem := do
  let x := f.name.text
  need (args.length == f.typeParams.length)
    s!"{x} takes {f.typeParams.length} type arguments, not {args.length}"
  let g ← get
  let found := g.instances.find? fun i => i.function == x && sameTys i.args args
  match found with
  | some i =>
    let some (_, item) := callable g.env.funcs "" i.name | throw "a copy without a signature"
    return item
  | none => do
    need (withinLimits g.env (g.instances.countP (·.function == x)) args)
      s!"monomorphization limit exceeded for {x}"
    let quoted ← check (args.mapM (quote s g.env deep))
    let subst := (f.typeParams.map (·.text)).zip quoted
    let c : Ctx := { free, subst }
    let params ← f.params.mapM fun | .mk y t u => do pure (Param.mk y (← c.paramType t) u)
    let ret ← c.paramType f.ret
    let name := x ++ "<" ++ String.intercalate ", " (args.map (spell g.env deep)) ++ ">"
    let item := { f with name := { f.name with text := name }, params, ret, typeParams := [] }
    modify fun g => { g with
      env := { g.env with funcs := g.env.funcs ++ [⟨"", item⟩] }
      instances := g.instances ++ [⟨x, args, name⟩]
      pending := g.pending ++ [⟨item, subst⟩] }
    return item

/-! ## Inference -/

/-- What is known of the type parameters. -/
abbrev Found := List (String × Ty)

def replace (x : String) (t : Ty) : Found → Found
  | [] => [(x, t)]
  | (y, u) :: rest => if x == y then (x, t) :: rest else (y, u) :: replace x t rest

/-- `unify_type_expr`: read a declared type against the type of a value. Other shapes say nothing here, and the
reader refuses the call. -/
def learn (ps : List String) : Nat → TypeExpr → Ty → Found → Check Found
  | 0, _, _, found => .ok found
  | n + 1, .mk k _, t, found => match k, t with
    | _, .never => .ok found
    | .path ⟨[x], _⟩ ts, t => match ts, t with
      | [], t =>
        if !ps.contains x.text then .ok found else
        let wide := sibling depth t
        match lookup x.text found with
        | none => .ok (replace x.text wide found)
        | some old =>
          if sameTy depth old wide || Ty.fits depth t old then .ok found
          else if Ty.fits depth old wide then .ok (replace x.text wide found)
          else .error s!"type parameter {x.text} matched two types"
      | [a], .set t => if x.text == "Set" then learn ps n a t found else .ok found
      | [a], .seq t => if x.text == "Seq" then learn ps n a t found else .ok found
      | [a], .opt t => if x.text == "Option" then learn ps n a t found else .ok found
      | [a, b], .map t u => if x.text == "Map" then do learn ps n b u (← learn ps n a t found) else .ok found
      | [a, b], .res t u => if x.text == "Result" then do learn ps n b u (← learn ps n a t found) else .ok found
      | _, _ => .ok found
    | .tuple ts, .tuple us =>
      if ts.length == us.length then (ts.zip us).foldlM (fun found (t, u) => learn ps n t u found) found
      else .ok found
    | _, _ => .ok found

/-- Calls and named callbacks use the same copies and inference checks. -/
def Free.inferred (w : Free) (f : FnItem) (found : Found) (s : Span) : T FnItem := do
  let x := f.name.text
  let ts ← f.typeParams.mapM fun p => match lookup p.text found with
    | some t => do
      need (!anyIn (fun | .never => true | _ => false) depth t) s!"cannot infer type parameter {p.text} for {x}"
      pure t
    | none => throw s!"cannot infer type parameter {p.text} for {x}"
  instantiate w f ts s

/-- Infer a named callback from the argument types and any expected return
type, as in Spock's `instantiate_generic_fn_as_value`. -/
def Free.callbackCopy (w : Free) (f : FnItem) (ts : List Ty) (want : Option Ty) (s : Span) : T FnItem := do
  need (f.params.length == ts.length) "callback arity"
  let ps := f.typeParams.map (·.text)
  let found ← (f.params.zip ts).foldlM (fun found (.mk _ t _, u) => learn ps depth t u found) []
  let found ← match want with
    | some t => learn ps depth f.ret t found
    | none => pure found
  w.inferred f found s

/-- Every type parameter inside is known. -/
def settled (ps : List String) (found : Found) (t : TypeExpr) : Bool :=
  (allNames deep (.type t)).all fun x => !ps.contains x || (lookup x found).isSome

def Free.quoted (free : Free) (found : Found) (s : Span) : T Ctx := do
  let env := (← get).env
  return { free, subst := ← found.mapM fun (x, t) => do pure (x, ← quote s env deep t) }

/-- The declared type, once its type parameters are known. -/
def Free.wanted (free : Free) (ps : List String) (found : Found) (t : TypeExpr) (s : Span) : T (Option Ty) := do
  if settled ps found t then some <$> (← free.quoted found s).known t else return none

/-! ## The walk

`Go` is the walk itself, one level down: it takes the locals and the type that the context wants. -/

abbrev Go := Ctx → Locals → Option Ty → Expr → T Expr

def positional (what : String) (xs : List Arg) : T (List Expr) :=
  xs.mapM fun | .mk none e => pure e | _ => throw ("an argument label in a call of " ++ what)

/-- A local that holds a closure has no value of its own. -/
def Ctx.local_ (_ : Ctx) (ls : Locals) (x : String) : T Unit := do
  if let some t := lookup x ls then
    need (fnAt (← get) t).isNone s!"the closure {x} escapes"

/-- The names that a pattern of a closure binds, read against the types of its parameters. -/
def Ctx.pattern (c : Ctx) (ls : Locals) (p : Pattern) (t : Ty) : T Locals := do
  match p with
  | .mk (.path ⟨[x], _⟩) _ => return (x.text, t) :: ls
  | .mk k s => do
    let (_, bs) ← lift "pattern" (letPattern (← c.env) t (.mk k s) s)
    return bindAll bs ls

/-- `lower_closure_expr_hints`. The arm takes the held values and the arguments by the names that the source has
for them, and then runs the body. -/
def closure (go : Go) (c : Ctx) (ls : Locals) (ps : List (Pattern × Option TypeExpr)) (ret : Option TypeExpr)
    (body : Expr) (hints : Option (List Ty)) (want : Option Ty) (s : Span) : T (Expr × Nat) := do
  if let some hs := hints then
    need (hs.length == ps.length) s!"expected a function of {hs.length} parameters, found {ps.length}"
  let used := allNames deep (.expr body)
  let ts ← ps.zipIdx.mapM fun ((_, ann), i) => match ann, hints.bind (nth · i) with
    | some a, h => do
      let t ← c.known a
      need (h.all (Ty.meets t)) "the type of a closure parameter"
      pure t
    | none, some t => pure t
    | none, none => throw "a closure parameter needs a type"
  -- Not `allNames`: the type in front of a pattern hides no local of that name.
  let own := ps.flatMap fun (p, _) => patternNames deep p
  -- Of two parameters with one name, Rust takes one with a pattern over a plain one, whatever their order.
  need (distinct own) "a closure binds a name twice"
  let held := (ls.map (·.1)).eraseDups.filterMap fun x =>
    if (used.contains x || (x == selfName && used.contains "self")) && !own.contains x then
      (lookup x ls).map (x, ·) else none
  -- Inside, the state is an ordinary local.
  let inside := fun (x : String) => if x == "self" then selfName else x
  let inner : Locals := held.map fun (x, t) => (inside x, t)
  -- The generated apply function has no impl. Resolve Self while walking
  -- this arm, before combining callbacks from different owners.
  let c' ← if used.contains "Self" then do
      need (!c.owner.isEmpty) "Self outside an impl"
      pure { c with subst := ("Self", app s c.owner []) :: c.subst }
    else pure { c with owner := "" }
  let inner ← (ps.zip ts).foldlM (fun ls ((p, _), t) => c'.pattern ls p t) inner
  let declared ← ret.mapM c.known
  if let (some t, some w) := (declared, want) then
    need (Ty.fits depth t w) "the result type of a closure"
  -- Lower ? before inferring locals such as `let y = read(x)? + 1;`.
  -- Each callback has its own return scope inside the generated dispatch.
  let env ← c'.env
  let body := match declared <|> want, body with
    | some t, .mk (.block b) span => returnBlock env t b span
    | _, _ => body
  let body ← go c' inner (declared <|> want) body
  if used.contains "Self" then
    need (every (fun n => !(names n).contains "Self") deep (.expr body)) "unresolved Self in a closure"
  let r ← match want <|> declared with
    | some r => pure r
    | none => c'.infer inner none body
  -- The apply function returns r. Check a different declared type inside this arm,
  -- so even an intermediate Nat result of an Int fold has to be nonnegative.
  let body := if declared.any (fun t => !sameTy depth t r) then
      block s [.let_ (bind s "result?") (ret.map c'.type) body s] (var s "result?")
    else body
  let k ← intern s ts r
  let j := ((nth (← get).fnTypes k).map (·.sites.length)).getD 0
  let ctor := closureName k j
  let env := (← get).env
  let binds ← (ps.zip ts).zipIdx.mapM fun (((p, _), t), i) => do
    pure (Stmt.let_ p (some (← quote s env deep t)) (var s (paramName i)) s)
  let arm := block s ((held.zipIdx.map fun ((x, _), i) => let_ s (inside x) (var s (heldName i))) ++ binds) body
  register s k { ctor, held, arm }
  let value := fun (x : String) => if x == "self" then Expr.mk .selfValue s else var s x
  return (if held.isEmpty then var s ctor else call s ctor (held.map (value ·.1)), k)

/-- `lower_callable_arg`: a closure, a parameter that holds one, or the name of a function. Nothing else is a
callback. -/
def callback (go : Go) (c : Ctx) (ls : Locals) (hints : Option (List Ty)) (want : Option Ty) :
    Expr → T (Expr × Nat)
  | .mk (.lambda .fn ps ret body) s =>
    closure go c ls (ps.map fun | .mk p t _ => (p, t)) ret body hints want s
  | .mk (.closure ps body) s =>
    closure go c ls (ps.map fun | .mk x t u => (.mk (.path ⟨[x], x.span⟩) u, some t)) none body hints want s
  | .mk (.lambda .pipe ..) _ => throw "a closure between bars"
  | .mk (.path p) s => do
    let signature := fun (ts : List Ty) => do
      need (hints.all (·.length == ts.length))
        s!"expected a function of {(hints.map (·.length)).getD 0} parameters, found {ts.length}"
      need (hints.all fun hs => (ts.zip hs).all fun (t, h) => Ty.meets t h) "the type of a callback parameter"
    let named := fun (owner : String) (f : FnItem) => do
      need (!f.isSpec) "a spec function as a value"
      need (f.selfParam.isNone && f.typeParams.isEmpty) "a callback with a receiver or type parameters"
      let top := { c with owner, subst := [] }
      let ts ← f.params.mapM fun | .mk _ t _ => top.known t
      signature ts
      let ret ← top.known f.ret
      need (want.all (Ty.fits depth ret)) "a callback of another type"
      let k ← intern s ts ret
      let some t := nth (← get).fnTypes k | throw "an unknown type of function"
      let key := some (owner, f.name.text)
      match t.sites.find? (·.function == key) with
      | some site => return (var s site.ctor, k)
      | none => do
        let ctor := closureName k t.sites.length
        -- A free generic names its copy. A member keeps the source's qualified path.
        let target := if owner.isEmpty then var s f.name.text else Expr.mk (.path p) s
        let args := (List.range ts.length).map fun i => Arg.mk none (var s (paramName i))
        register s k { ctor, held := [], function := key, arm := .mk (.call target args) s }
        return (var s ctor, k)
    let g ← get
    match p.segments with
    | [owner, x] => do
      let some (_, f) := member g.env g.env.funcs owner.text x.text
        | throw s!"{owner.text}::{x.text} is no function"
      named owner.text f
    | [x] => do
      if let some t := lookup x.text ls then
        let some k := fnAt g t | throw s!"{x.text} is no function"
        signature (((nth g.fnTypes k).map (·.params)).getD [])
        return (.mk (.path p) s, k)
      if let some f := c.free.generic? x.text then
        let some ts := hints | throw "a generic callback needs parameter types"
        return ← named "" (← c.free.callbackCopy f ts want s)
      let some (_, f) := callable g.env.funcs "" x.text | throw s!"{x.text} is no function"
      named "" f
    | _ => throw "a callback that is no closure and no function"
  | _ => throw "a callback that is no closure and no function"

def literal : Expr → Bool
  | .mk (.closure ..) _ | .mk (.lambda ..) _ => true
  | _ => false

/-- One argument of a call whose types are still open, and what it says of them. -/
def Ctx.argument (go : Go) (c : Ctx) (ls : Locals) (ps : List String) (found : Found) (t : TypeExpr) (e : Expr) :
    T (Expr × Option Nat × Found) := do
  let s := SourceSem.exprSpan e
  match t with
  | .mk (.fnType ts r) _ => do
    let hints ← ts.mapM fun t => c.free.wanted ps found t s
    let hints := if hints.all (·.isSome) then some (hints.filterMap id) else none
    let (e, k) ← callback go c ls hints (← c.free.wanted ps found r s) e
    let some f := nth (← get).fnTypes k | throw "an unknown type of function"
    need (f.params.length == ts.length) s!"expected a function of {ts.length} parameters, found {f.params.length}"
    let found ← ((ts ++ [r]).zip (f.params ++ [f.ret])).foldlM (fun found (t, u) => learn ps depth t u found) found
    return (e, some k, found)
  | t => do
    let want ← c.free.wanted ps found t s
    let e ← go c ls want e
    let has ← c.infer ls want e
    need (want.isSome || !anyIn (fun | .never => true | _ => false) depth has) "an argument whose type nothing decides"
    return (e, none, ← learn ps depth t has found)

/-- The arguments that `which` picks. The others keep their place. -/
def Ctx.pass (go : Go) (c : Ctx) (ls : Locals) (ps : List String) (which : Expr → Bool) :
    List (Expr × TypeExpr × Option (Expr × Option Nat)) → Found →
      T (List (Expr × TypeExpr × Option (Expr × Option Nat)) × Found)
  | [], found => pure ([], found)
  | (e, t, done) :: rest, found => do
    if which e then
      let (e', k, found) ← c.argument go ls ps found t e
      let (rest, found) ← c.pass go ls ps which rest found
      return ((e, t, some (e', k)) :: rest, found)
    else
      let (rest, found) ← c.pass go ls ps which rest found
      return ((e, t, done) :: rest, found)

/-- `call_generic_fn`. -/
def Ctx.generic (go : Go) (c : Ctx) (ls : Locals) (hint : Option Ty) (f : FnItem) (types : Option (List TypeExpr))
    (args : List Arg) (s : Span) : T Expr := do
  let x := f.name.text
  let args ← positional x args
  need (args.length == f.params.length) s!"{x} takes {f.params.length} arguments, not {args.length}"
  let paramOf := fun | Param.mk _ t _ => t
  let fnOf := fun (t : TypeExpr) => do
    let g ← get
    return match t with
      | .mk (.path ⟨[v], _⟩ []) _ => (declAt g.env v.text).bind fun i => fnAt g (.data i)
      | _ => none
  match types with
  | some ts => do
    let item ← instantiate c.free f (← ts.mapM c.known) s
    let top : Ctx := { free := c.free }
    let es ← (args.zip item.params).mapM fun (e, p) => do
      match ← fnOf (paramOf p) with
      | some k => do
        let some t := nth (← get).fnTypes k | throw "an unknown type of function"
        let (e, k') ← callback go c ls (some t.params) (some t.ret) e
        need (Nat.beq k k') "a callback of another type"
        pure e
      | none => do go c ls (some (← top.known (paramOf p))) e
    return call s item.name.text es
  | none => do
    let ps := f.typeParams.map (·.text)
    let found ← match hint with
      | some t => learn ps depth f.ret t []
      | none => pure []
    let rows := (args.zip f.params).map fun (e, p) => (e, paramOf p, none)
    -- A closure learns the types of its parameters from the other arguments.
    let (rows, found) ← c.pass go ls ps (!literal ·) rows found
    let (rows, found) ← c.pass go ls ps literal rows found
    let item ← c.free.inferred f found s
    let es ← (rows.zip item.params).mapM fun ((_, _, done), p) => do
      let some (e, k) := done | throw "an argument that no pass read"
      if let some k := k then
        need ((← fnOf (paramOf p)).any (Nat.beq k)) "a callback of another type"
      pure e
    return call s item.name.text es

/-! ### Sequences -/

/-- `fold` walks the places of the sequence from the left. The function calls itself for the rest. -/
def Fold.item (f : Fold) (env : Env) (s : Span) (h : Nat) : Check FnItem := do
  let v := var s
  let step := call s (applyName f.fn) [v "f?", v "acc?", .mk (.index (v "xs?") (v "i?")) s]
  let body := Expr.mk (.if_ (binary s .ge (v "i?") (v "n?")) (.mk [] (v "acc?") s)
    (some (call s (foldName h) [v "xs?", binary s .add (v "i?") (int s 1), v "n?", step, v "f?"]))) s
  let acc ← quote s env deep f.acc
  return function s (foldName h)
    [param s "xs?" (app s "Seq" [← quote s env deep f.elem]), param s "i?" (app s "Int" []),
     param s "n?" (app s "Int" []), param s "acc?" acc, param s "f?" (app s (variantName f.fn) [])] acc body

def foldFor (s : Span) (f : Fold) : T String := do
  let g ← get
  match placeOf (fun h : Fold => Nat.beq h.fn f.fn && sameTys [h.elem, h.acc] [f.elem, f.acc]) g.folds with
  | some h => return foldName h
  | none => do
    let h := g.folds.length
    let item ← f.item g.env s h
    set { g with folds := g.folds ++ [f], env := { g.env with funcs := g.env.funcs ++ [(⟨"", item⟩ : Callable)] } }
    return foldName h

/-- Spock applies a predicate of `all` and `any` in place, while the walk makes a function of it. So an
annotation that the element does not take on is left out. -/
def Ctx.predicate (c : Ctx) (elem : Ty) (f : Expr) : T Expr := do
  let read := fun (p : Pattern) (t : TypeExpr) (body : Expr) => do
    let declared ← c.known t
    need (Ty.fits depth declared elem) "the type of a closure parameter"
    if leavesEarly depth body then return true
    let has ← lift "the type of a callback parameter" (declared.settle elem (SourceSem.exprSpan body))
    if sameTy depth declared has then return true
    -- A parameter called `self` hides one only inside a method.
    need (!(patternNames deep p).contains "self") "a closure parameter called self"
    return false
  match f with
  | .mk (.lambda .fn [.mk p (some t) a] ret body) s =>
    if ← read p t body then return f
    return .mk (.lambda .fn [.mk p none a] ret body) s
  | .mk (.closure [.mk x t a] body) s =>
    let p : Pattern := .mk (.path ⟨[x], x.span⟩) a
    if ← read p t body then return f
    return .mk (.lambda .fn [.mk p none a] none body) s
  | f => return f

/-- Spock quantifies over set elements and over the indices of a sequence.
Keep the predicate inside the quantifier so that it short-circuits on the same element. -/
def Ctx.quantified (go : Go) (c : Ctx) (ls : Locals) (recv : Expr) (elem : Ty) (m : String)
    (f : Expr) (s : Span) (indexed : Bool) : T Expr := do
  let (f, k) ← callback go c ls (some [elem]) (some .bool) (← c.predicate elem f)
  let xs := var s "xs?"
  let name := if indexed then "i?" else "x?"
  let x := var s name
  let domain := if indexed then Expr.mk (.range (int s 0) (len s xs) false) s else xs
  let arg := if indexed then Expr.mk (.index xs x) s else x
  let q := if m == "any" then Quant.exists_ else Quant.all
  return block s [let_ s "xs?" recv, let_ s "f?" f]
    (.mk (.quant q [.mk (bind s name) (.in_ domain) s]
      (.mk [] (call s (applyName k) [var s "f?", arg]) s)) s)

/-- The sequence is read once, before the callback. -/
def Ctx.sequence (go : Go) (c : Ctx) (ls : Locals) (recv : Expr) (elem : Ty) (m : String) (args : List Expr)
    (s : Span) : T Expr := do
  let v := var s
  match m, args with
  | "map", [f] => do
    let (f, k) ← callback go c ls (some [elem]) none f
    -- `Rec.expr` knows the binder `x?`, and gives this sequence its own type.
    return block s [let_ s "xs?" recv, let_ s "f?" f]
      (.mk (.seqOf (call s (applyName k) [v "f?", v "x?"]) [.mk (bind s "x?") (.in_ (v "xs?")) s] none) s)
  | "all", [f] | "any", [f] => c.quantified go ls recv elem m f s (indexed := true)
  | "fold", [init, f] => do
    let init ← go c ls none init
    let acc := sibling depth (← c.infer ls none init)
    let (f, k) ← callback go c ls (some [acc, elem]) (some acc) f
    let h ← foldFor s ⟨k, elem, acc⟩
    return block s [let_ s "xs?" recv] (call s h [v "xs?", int s 0, len s (v "xs?"), init, f])
  | m, args => throw s!"{m} on a sequence with {args.length} arguments"

/-! ### Statements and binders -/

/-- The type of what a `let` binds. `one_of`, an action call and `?` give something else than their value. -/
def Ctx.given (c : Ctx) (ls : Locals) (e : Expr) : T Ty := do
  if let .mk (.try_ x) _ := e then
    match ← c.infer ls none x with
    | .res t _ | .opt t => return t
    | _ => throw "? on no result"
  if let .mk (.call (.mk (.path ⟨[f], _⟩) _) [.mk _ x]) _ := e then
    if f.text == "one_of" then
      match ← c.infer ls none x with
      | .set t => return t
      | _ => throw "one_of on no set"
  -- A unary free action has the same call shape as one_of.
  let env ← c.env
  match ← lift "untyped" ((elaborator elabFuel env).action? env ls e) with
  | some (_, t) => return t
  | none => c.infer ls none e

/-- Select a direct call returning a callback only at a local binding. -/
def Ctx.returned? (c : Ctx) (ls : Locals) (e : Expr) : Option (FnItem × List Arg × Span) := do
  let .mk (.call (.mk (.path ⟨[x], _⟩) _) args) s := e | none
  guard (lookup x.text ls).isNone
  let f ← c.free.higher? x.text
  guard (returnsCallback f)
  return (f, args, s)

/-- An expression with a name for the payload of each `?` in it, and the types of these names. -/
def Ctx.payloads (c : Ctx) : Nat → Locals → Expr → T (Locals × Expr)
  | 0, _, _ => throw "too many question marks"
  | n + 1, ls, e => do
    let some (before, value, x, rest) := firstTry n e | return (ls, e)
    let ls ← before.foldlM (fun ls st => match st with
      | .let_ p none e _ => do c.pattern ls p (← c.infer ls none e)
      | _ => throw "an operand before a question mark") ls
    match ← c.infer ls none value with
    | .res t _ | .opt t => c.payloads n ((x, t) :: ls) rest
    | _ => throw "? on no result"

/-- The type of a local whose `let` is annotated: the value's own unless the annotation rebuilds it. The payload
of a `?` has the written type. An action call has exactly it. -/
def Ctx.annotated (c : Ctx) (ls : Locals) (want : Ty) (e : Expr) : T Ty := do
  -- With no `Int` and no range in it, only the written type is left.
  if !anyIn (fun | .int | .range .. => true | _ => false) depth want then return want
  match e with
  | .mk (.try_ _) _ => return want
  | .mk (.call (.mk (.path ⟨[f], _⟩) _) [.mk _ x]) s =>
    if f.text == "one_of" then
      let has ← c.infer ls (some (.set want)) x
      let .set t ← lift "one_of" ((Ty.set want).settle has s) | throw "one_of on no set"
      return t
  | _ => pure ()
  let env ← c.env
  match ← lift "untyped" ((elaborator elabFuel env).action? env ls e) with
  | some _ => return want
  | none =>
    let (ls, e) ← c.payloads depth ls e
    lift "the type of a let" (want.settle (← c.infer ls (some want) e) (SourceSem.exprSpan e))

def stmt (go : Go) (c : Ctx) (ls : Locals) : Stmt → T (Stmt × Locals)
  | .require e s => do return (.require (← go c ls (some .bool) e) s, ls)
  | .requireLet p e s => do
    let e ← go c ls none e
    let (_, bs) ← lift "pattern" (F0.V11.pattern (← c.env) depth (← c.infer ls none e) p)
    return (.requireLet p e s, bindAll bs ls)
  | .let_ p t e s => do
    if let (none, some (f, args, loc)) := (t, c.returned? ls e) then
      let value ← c.generic go ls none f (some []) args loc
      return (.let_ p none value s, ← c.pattern ls p (← c.infer ls none value))
    if t.isNone && literal e then
      let (value, k) ← callback go c ls none none e
      let some f := nth (← get).fnTypes k | throw "an unknown type of function"
      return (.let_ p none value s, ← c.pattern ls p (.data f.place))
    let want ← t.mapM c.known
    let e ← go c ls want e
    let has ← match want with
      | some t => c.annotated ls t e
      | none => c.given ls e
    return (.let_ p (t.map c.type) e s, ← c.pattern ls p has)

def stmts (go : Go) (c : Ctx) : Locals → List Stmt → T (List Stmt × Locals)
  | ls, [] => pure ([], ls)
  | ls, x :: xs => do
    let (x, ls) ← stmt go c ls x
    let (xs, ls) ← stmts go c ls xs
    return (x :: xs, ls)

def body (go : Go) (c : Ctx) (ls : Locals) (hint : Option Ty) : Block → T Block
  | .mk ss e s => do
    let (ss, ls) ← stmts go c ls ss
    return .mk ss (← go c ls hint e) s

/-- A copy of a function does not enumerate its type parameter: a range and `Int` differ there, and inference may
choose either. -/
def binder (go : Go) (c : Ctx) (ls : Locals) (hint : Option Ty) : Binder → T (Binder × Locals)
  | .mk p d s => do
    let d ← match d with
      | .in_ e => Domain.in_ <$> go c ls hint e
      | .type t => do
        need ((allNames deep (.type t)).all fun x => (lookup x c.subst).isNone) "a type parameter as a domain"
        pure (.type t)
    let env ← c.env
    let (_, ls) ← lift "binder" ((elaborator elabFuel env).binders env true ls [.mk p d s] hint)
    return (.mk p d s, ls)

def binders (go : Go) (c : Ctx) (ls : Locals) (bs : List Binder) (hint : Option Ty := none) :
    T (List Binder × Locals) :=
  match bs with
  | [] => pure ([], ls)
  | b :: bs => do
    let (b, ls) ← binder go c ls hint b
    let (bs, ls) ← binders go c ls bs none
    return (b :: bs, ls)

/-! ### Expressions -/

/-- Align the declared parameters with the written argument list. Dot syntax
already supplies the receiver. A qualified call writes it as argument zero. -/
private def parameterTypes (env : Env) (owner : String) (f : FnItem) (dot : Bool) : List (Option Ty) :=
  let ts := f.params.map fun | .mk _ t _ => (typeOf { env with owner } depth t).toOption
  match dot, f.selfParam with
  | true, none => ts.drop 1
  | false, some _ => (declAt env owner).map Ty.data :: ts
  | _, _ => ts

/-- Expected parameter types for a function, action or positional constructor.
As in Rec.call, a declared function takes precedence over a constructor. -/
def Ctx.wants (c : Ctx) (p : Path) (hint : Option Ty) : T (List (Option Ty)) := do
  let env ← c.env
  let constructor := fun (p : Path) =>
    match ctorPath env hint p with
    | some (_, _, .positional ts) => ts.map fun t => (typeOf env depth t).toOption
    | some _ => []
    | none => match texts p, hint with
      | ["Some"], some (.opt t) | ["Ok"], some (.res t _) | ["Err"], some (.res _ t) => [some t]
      | _, _ => []
  let read := fun (owner : String) (f : FnItem) => parameterTypes env owner f (dot := false)
  return match p.segments with
    | [x] => match callable (env.funcs ++ env.acts) "" x.text with
      | some (_, f) => read "" f
      | none => constructor p
    | [t, x] =>
      let members := env.funcs ++ env.acts
      -- Before a member a declared `Self` is that type. It gives no hint, so no argument takes a type from here.
      if t.text == "Self" && (declAt env "Self").isSome then [] else
      match member env members t.text x.text with
      | some (_, f) => read t.text f
      | none =>
        -- An alias has no functions. Give no hint either where its type has one of this name.
        if ((qualifier env t.text).bind (nth env.decls)).any (fun (owner, _) => (callable members owner x.text).isSome)
        then [] else constructor p
    | _ => []

/-- As in `Rec.structure_`, try a struct first, then the named payload of a variant. -/
def Ctx.fieldWants (c : Ctx) (hint : Option Ty) (p : Path) : T (List (String × Ty)) := do
  let env ← c.env
  if let some (_, .struct fs) := (structNamed env p).bind (nth env.decls) then
    return (fieldTypes env fs).toOption.getD []
  let some (_, _, .named fs) := ctorPath env hint p | return []
  return (fieldTypes env fs).toOption.getD []

def Ctx.args (go : Go) (c : Ctx) (ls : Locals) (wants : List (Option Ty)) (xs : List Arg) : T (List Arg) :=
  xs.zipIdx.mapM fun | (.mk x e, i) => do return .mk x (← go c ls (nth wants i).join e)

def Ctx.call (go : Go) (c : Ctx) (ls : Locals) (hint : Option Ty) (f : Expr) (args : List Arg) (s : Span) :
    T Expr := do
  match f with
  | .mk (.path ⟨[x], a⟩) u => match lookup x.text ls with
    | some t => do
      let g ← get
      match (fnAt g t).bind fun k => (nth g.fnTypes k).map (k, ·) with
      -- A call of a parameter that holds a closure.
      | some (k, t) => do
        let es ← positional x.text args
        need (es.length == t.params.length) s!"{x.text} takes {t.params.length} arguments, not {es.length}"
        let es ← (es.zip t.params).mapM fun (e, t) => go c ls (some t) e
        return F0.V11.Specialize.call s (applyName k) (.mk (.path ⟨[x], a⟩) u :: es)
      | none => return .mk (.call f (← c.args go ls [] args)) s
    | none => do
      if let some item := c.free.generic? x.text then return ← c.generic go ls hint item none args s
      -- Keep the declared signature. The called copy has no type arguments
      -- and receives closure variants in the callback positions.
      if let some item := c.free.higher? x.text then
        need (!returnsCallback item) "a closure escapes"
        return ← c.generic go ls hint item (some []) args s
      return .mk (.call f (← c.args go ls (← c.wants ⟨[x], a⟩ hint) args)) s
  | .mk (.genericPath ⟨[x], _⟩ ts none) _ => do
    need (lookup x.text ls).isNone "type arguments of a local"
    let some item := c.free.generic? x.text | throw "type arguments of no generic function"
    c.generic go ls hint item (some ts) args s
  | .mk (.path p) _ => return .mk (.call f (← c.args go ls (← c.wants p hint) args)) s
  | f => return .mk (.call (← go c ls none f) (← c.args go ls [] args)) s

/-- The type of a callback's parameter, as in `Rec.callback`: the declared one if Spock calls the callback as a
function, and otherwise that of an annotated `let`. -/
def Ctx.parameter (c : Ctx) (inPlace : Bool) (body : Expr) (declared : Option TypeExpr) (actual : Ty) : T Ty := do
  let some t := declared | return actual
  let t ← c.known t
  need (Ty.fits depth t actual) "the type of a callback parameter"
  if inPlace && !leavesEarly depth body then
    lift "the type of a callback parameter" (t.settle actual (SourceSem.exprSpan body))
  else return t

/-- Walk the body of a callback applied in place. Map predicates take
both the key and value. All other callbacks here take one argument. -/
def Ctx.applied (go : Go) (c : Ctx) (ls : Locals) (ts : List Ty) (inPlace : Bool := true) : Arg → T Arg
  | .mk label e@(.mk (.path ⟨[x], _⟩) s) => do
    let g ← get
    if let some k := (lookup x.text ls).bind (fnAt g) then
      let ns := (List.range ts.length).map paramName
      let body := F0.V11.Specialize.call s (applyName k) (e :: ns.map (var s))
      let ps := ns.map fun y => Surface.ClosureParam.mk (bind s y) none s
      return .mk label (.mk (.lambda .fn ps none body) s)
    if (lookup x.text ls).isNone then
      if let some f := c.free.generic? x.text then
        let item ← c.free.callbackCopy f ts none s
        return .mk label (var s item.name.text)
    return .mk label (← go c ls none e)
  | .mk x (.mk (.closure ps body) s) => do
    need (ps.length == ts.length) "callback arity"
    let ls ← (ps.zip ts).foldlM (fun ls (.mk y t _, u) => do
      pure ((y.text, ← c.parameter inPlace body (some t) u) :: ls)) ls
    let body ← go c ls none body
    return .mk x (.mk (.closure (ps.map fun | .mk y t a => .mk y (c.type t) a) body) s)
  | .mk x (.mk (.lambda .fn ps ret body) s) => do
    need (ps.length == ts.length) "callback arity"
    let ls ← (ps.zip ts).foldlM (fun ls (.mk p t _, u) => do c.pattern ls p (← c.parameter inPlace body t u)) ls
    let declared ← ret.mapM c.known
    -- A callback applied in place still has its own return scope.
    -- Lower ? before inferring locals such as let y = read(x)? + 1.
    let body ← match declared, body with
      | some t, .mk (.block b) span => do pure (returnBlock (← c.env) t b span)
      | _, _ => pure body
    let body ← go c ls declared body
    return .mk x (.mk (.lambda .fn (ps.map fun | .mk p t a => .mk p (t.map c.type) a) (ret.map c.type) body) s)
  | .mk x e => do return .mk x (← go c ls none e)

/-- Resolve a generic name only in a callback position. The payload fixes
the input type. Only Option.filter also supplies a result type. -/
private def Ctx.payloadCallback? (c : Ctx) (ls : Locals) (r : Expr) (m : String) (args : List Arg) :
    T (Option Arg) := do
  let [.mk none (.mk (.path ⟨[x], _⟩) s)] := args | return none
  if (lookup x.text ls).isSome then return none
  let some f := c.free.generic? x.text | return none
  let input := match ← c.infer ls none r, m with
    | .opt u, "map" | .opt u, "and_then" | .opt u, "filter"
    | .res u _, "map" | .res u _, "and_then" | .res _ u, "map_err" => some u
    | _, _ => none
  let some input := input | return none
  let want := if m == "filter" then some Ty.bool else none
  let item ← c.free.callbackCopy f [input] want s
  return some (.mk none (var s item.name.text))

def Ctx.method (go : Go) (c : Ctx) (ls : Locals) (r : Expr) (m : Ident) (args : List Arg) (s : Span) : T Expr := do
  let r ← go c ls none r
  if let some arg ← c.payloadCallback? ls r m.text args then
    return .mk (.method r m [arg]) s
  -- A local function is already a closure variant. Let the receiver decide
  -- whether it is applied here before treating the argument as an escape.
  let g ← get
  let hasCallback := args.any fun
    | .mk _ (.mk (.path ⟨[x], _⟩) _) => match lookup x.text ls with
      | some t => (fnAt g t).isSome
      | none => (c.free.generic? x.text).isSome
    | .mk _ e => literal e
  if hofs.contains m.text || hasCallback then
    match ← c.infer ls none r with
    | .seq t =>
      if hofs.contains m.text then return ← c.sequence go ls r t m.text (← positional m.text args) s
      if ["filter", "count", "flat_map", "find"].contains m.text then
        return .mk (.method r m (← args.mapM (c.applied go ls [t] (inPlace := false)))) s
    | .set t =>
      if ["map", "filter", "count", "flat_map"].contains m.text then
        return .mk (.method r m (← args.mapM (c.applied go ls [t]))) s
      if m.text == "all" || m.text == "any" then
        let [f] ← positional m.text args | throw s!"{m.text} expects one predicate"
        return ← c.quantified go ls r t m.text f s (indexed := false)
    | .map k v =>
      if ["filter", "all", "any", "map_values"].contains m.text then
        let ts := if m.text == "map_values" then [v] else [k, v]
        return .mk (.method r m (← args.mapM (c.applied go ls ts))) s
    | .opt u => return .mk (.method r m (← args.mapM (c.applied go ls [u]))) s
    | .res u e =>
      return .mk (.method r m (← args.mapM (c.applied go ls [if m.text == "map_err" then e else u]))) s
    | _ => pure ()
  -- Specialize nested calls from the receiver's declared parameters or
  -- the element and key types of a collection.
  let wants ← if args.all (fun a => every c.free.unnamed deep (ofArg a)) then pure [] else do
    let env ← c.env
    match (elaborator elabFuel env).inf ls none r, m.text with
    | .ok (_, .seq t), "push" => pure [some t]
    | .ok (_, .seq t), "update" => pure [some Ty.int, some t]
    | .ok (_, .map k v), "update" => pure [some k, some v]
    | .ok (_, .map k _), "contains_key" | .ok (_, .map k _), "remove" => pure [some (probe k)]
    | .ok (_, .data d), _ =>
      let some (owner, _) := nth env.decls d | pure []
      let some (_, f) := callable (env.funcs ++ env.acts) owner m.text | pure []
      pure (parameterTypes env owner f (dot := true))
    | _, _ => pure []
  return .mk (.method r m (← c.args go ls wants args)) s

private def Ctx.siblingType (c : Ctx) (ls : Locals) (e : Expr) : T (Option Ty) := do
  match (elaborator elabFuel (← c.env)).inf ls none e with
  | .ok (_, t) => pure (some (sibling depth t))
  | _ => pure none

def Ctx.arms (go : Go) (c : Ctx) (ls : Locals) (hint : Option Ty) (e : Expr) (arms : List (Arm × Option Expr)) :
    T (Expr × List (Arm × Option Expr)) := do
  let e ← go c ls none e
  let t ← c.infer ls none e
  let read := fun (want : Option Ty) (row : Arm × Option Expr) => do
    let (.mk p b s, g) := row
    let (_, bs) ← lift "pattern" (F0.V11.pattern (← c.env) depth t p)
    let inner := bindAll bs ls
    let body ← go c inner want b
    return ((Arm.mk p body s, ← g.mapM (go c inner (some .bool))), inner)
  let body := fun (row : Arm × Option Expr) => match row.1 with | .mk _ b _ => b
  let visit := fun (want : Option Ty) (rows : List (Arm × Option Expr)) =>
    rows.mapM fun row => do return (← read want row).1
  if hint.isSome || arms.all (fun row => every c.free.unnamed deep (.expr (body row))) then
    return (e, ← visit hint arms)
  -- Infer the first independent body with its own pattern in scope.
  -- Only its result type is available to the other arms.
  let (before, rest) := arms.span (needsContext depth ∘ body)
  let first :: after := rest | return (e, ← visit none arms)
  let (first, inner) ← read none first
  let want ← c.siblingType inner (body first)
  return (e, (← visit want before) ++ first :: (← visit want after))

/-- Spock's same_type reads the first independent item once. Its type
guides generic calls on either side, without moving the item. -/
private def Ctx.items (go : Go) (c : Ctx) (ls : Locals) (elem : Option Ty)
    (xs : List Expr) : T (List Expr) := do
  if elem.isSome || xs.all (fun x => every c.free.unnamed deep (.expr x)) then
    return ← xs.mapM (go c ls elem)
  let (before, rest) := xs.span (needsContext depth)
  let first :: after := rest | return ← xs.mapM (go c ls none)
  let first ← go c ls none first
  let other := go c ls (← c.siblingType ls first)
  return (← before.mapM other) ++ first :: (← after.mapM other)

def expr (go : Go) (c : Ctx) (ls : Locals) (hint : Option Ty) : Expr → T Expr
  | .mk k s => do
    let sub := go c ls none
    let elem := match hint with | some (.set t) | some (.seq t) => some t | _ => none
    let k ← match k with
      | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .hole => pure k
      | .selfValue =>
        return if (lookup "self" ls).isNone && (lookup selfName ls).isSome then var s selfName else .mk k s
      | .path p => do
        if let [x] := p.segments then
          c.local_ ls x.text
          need ((lookup x.text ls).isSome || (c.free.generic? x.text).isNone) "a generic function as a value"
        pure k
      | .genericPath .. => throw "a generic function as a value"
      | .closure .. | .lambda .. => throw "a closure escapes"
      | .tuple xs => do
        let hs := match hint with | some (.tuple ts) => ts.map some | _ => []
        ExprKind.tuple <$> xs.zipIdx.mapM fun (x, i) => go c ls (nth hs i).join x
      | .set xs => .set <$> c.items go ls elem xs
      | .seq xs => .seq <$> c.items go ls elem xs
      | .setOf v bs f => do
        let (bs, ls) ← binders go c ls bs
        pure (.setOf (← go c ls elem v) bs (← f.mapM (go c ls (some .bool))))
      | .seqOf v bs f => do
        let (bs, ls) ← binders go c ls bs
        pure (.seqOf (← go c ls elem v) bs (← f.mapM (go c ls (some .bool))))
      | .map xs => do
        let entry := fun a b (pair : Expr × Expr) => do
          pure (← go c ls a pair.1, ← go c ls b pair.2)
        match hint, xs with
        | some (.map a b), _ => ExprKind.map <$> xs.mapM (entry (some a) (some b))
        | none, first :: rest =>
          -- Spock takes the key and value types from the first pair.
          -- Keep reading entries in order, even when both sides are calls.
          let (key, value) ← entry none none first
          let expected := fun (first : Expr) (side : Expr × Expr → Expr) => do
            if rest.all (fun p => every c.free.unnamed deep (.expr (side p))) then return none
            c.siblingType ls first
          let a ← expected key Prod.fst
          let b ← expected value Prod.snd
          pure (.map ((key, value) :: (← rest.mapM (entry a b))))
        | _, _ => ExprKind.map <$> xs.mapM (entry none none)
      | .mapOf a b bs => do
        let t := match hint with | some (.map _ t) => some t | _ => none
        let (bs, ls) ← binders go c ls bs (mapDomainHint hint a bs)
        pure (.mapOf (← go c ls none a) (← go c ls t b) bs)
      | .struct p ts fs base => do
        let p := match p.segments, ts with
          | [x], [] =>
            if x.text == "Self" && !c.owner.isEmpty && (lookup "Self" c.subst).isSome
            then path x.span c.owner else p
          | _, _ => p
        let want ← c.fieldWants hint p
        let fs ← fs.mapM fun (x, e) => match e with
          | some e => do pure (x, some (← go c ls (lookup x.text want) e))
          | none => do
            c.local_ ls x.text
            pure (x, none)
        pure (.struct p (ts.map c.type) fs (← base.mapM sub))
      | .call f args => return ← c.call go ls hint f args s
      | .method r m args => return ← c.method go ls r m args s
      | .field e f => do pure (.field (← sub e) f)
      | .component e i a => do pure (.component (← sub e) i a)
      | .index a b => do
        let a ← sub a
        let key ← if every c.free.unnamed deep (.expr b) then pure none else do
          match (elaborator elabFuel (← c.env)).inf ls none a with
          | .ok (_, .map k _) => pure (some k)
          | .ok (_, .seq _) | .ok (_, .text) => pure (some Ty.int)
          | _ => pure none
        pure (.index a (← go c ls key b))
      | .unary o e => do pure (.unary o (← sub e))
      | .binary .in_ a b => do
        -- A context-dependent set takes its type from the probe instead.
        if needsContext depth b || every c.free.unnamed deep (.expr a) then
          pure (.binary .in_ (← sub a) (← sub b))
        else
          let b ← sub b
          let want := match (elaborator elabFuel (← c.env)).inf ls none b with
            | .ok (_, .set t) => some (probe t)
            | _ => none
          pure (.binary .in_ (← go c ls want a) b)
      | .binary o a b => match o with
        | .eq | .ne => do
          -- Follow Rec.pair's type direction, keeping the original operand order.
          let right := (needsContext depth a || (integerLiteral a && !integerLiteral b)) && !needsContext depth b
          let (first, second) := if right then (b, a) else (a, b)
          let first ← sub first
          let want ← if every c.free.unnamed deep (.expr second) then pure none else do
            match (elaborator elabFuel (← c.env)).inf ls none first with
            | .ok (_, t) => pure (some (if right then t else sibling depth t))
            | _ => pure none
          let second ← go c ls want second
          pure (if right then .binary o second first else .binary o first second)
        | _ => do
          -- As in Rec.binary, subtraction and intersection can discard
          -- negative elements before the result crosses a Nat boundary.
          let h := match o, hint with
            | .and, _ | .or, _ | .implies, _ => some Ty.bool
            | .concat, some (.seq _) | .union, some (.set _) => hint
            | .sub, some (.set _) | .intersect, some (.set _) => hint.map probe
            | _, _ => none
          pure (.binary o (← go c ls h a) (← go c ls h b))
      | .range a b i => do pure (.range (← sub a) (← sub b) i)
      | .if_ a t e => do
        let a ← go c ls (some .bool) a
        match hint, t, e with
        | none, .mk _ tail u, some other =>
          if needsContext depth tail && !needsContext depth other then
            let other ← sub other
            let want ← if every c.free.unnamed deep (.expr tail) then pure none else c.siblingType ls other
            pure (.if_ a (← body go c ls want t) (some other))
          else
            let t ← body go c ls none t
            -- Infer the whole block so the tail can refer to its local bindings.
            let want ← if every c.free.unnamed deep (.expr other) then pure none
              else c.siblingType ls (.mk (.block t) u)
            pure (.if_ a t (some (← go c ls want other)))
        | _, _, _ => pure (.if_ a (← body go c ls hint t) (← e.mapM (go c ls hint)))
      | .match_ e as => do
        let (e, rows) ← c.arms go ls hint e (as.map (·, none))
        pure (.match_ e (rows.map (·.1)))
      | .guardedMatch e as => do
        let (e, rows) ← c.arms go ls hint e as
        pure (.guardedMatch e rows)
      | .try_ e => do pure (.try_ (← sub e))
      | .block b => .block <$> body go c ls hint b
      | .within n b => .within n <$> body go c ls hint b
      | .quant q bs b => do
        let (bs, ls) ← binders go c ls bs
        pure (.quant q bs (← body go c ls none b))
      | .any bs b => do
        let (bs, ls) ← binders go c ls bs
        match b with
        | .arms es => do pure (.any bs (.arms (← es.mapM (go c ls hint))))
        | .block b => do pure (.any bs (.block (← body go c ls hint b)))
      | .random x e b => do
        let e ← sub e
        let .set t ← c.infer ls none e | throw "random on no set"
        pure (.random x e (← body go c ((x.text, t) :: ls) hint b))
    return .mk k s

def walk : Nat → Go
  | 0, _, _, _, _ => throw "too deep a tree"
  | n + 1, c, ls, hint, e => expr (walk n) c ls hint e

/-- Keep formula operators and predicate parameters in place for the temporal reader.
Only the body of a typed state predicate is an ordinary Boolean expression. Its
callbacks can capture both the state parameter and surrounding binder values. -/
private def formulaWalk : Nat → Go
  | 0, _, _, _, _ => throw "too deep a tree"
  | n + 1, c, ls, _, .mk k s => do
    let sub := formulaWalk n c ls none
    let k ← match k with
      | .lambda .fn [p@(.mk pat (some t) _)] ret e => do
        let inner ← c.pattern ls pat (← c.known t)
        pure (.lambda .fn [p] ret (← walk n c inner (some .bool) e))
      | .closure [p@(.mk x t _)] e => do
        let inner := (x.text, ← c.known t) :: ls
        pure (.closure [p] (← walk n c inner (some .bool) e))
      | .call f args => do
        -- The callee stays as written, so it has to be a name, and not that of a generic function.
        let named := match f with
          | .mk (.path _) _ => c.free.unnamed (.expr f)
          | _ => false
        need named "a generic call outside a typed state predicate"
        pure (.call f (← c.args (formulaWalk n) ls [] args))
      | .quant q bs (.mk [] e a) => do
        let (bs, inner) ← binders (walk n) c ls bs
        pure (.quant q bs (.mk [] (← formulaWalk n c inner none e) a))
      | .block (.mk [] e a) => do pure (.block (.mk [] (← sub e) a))
      | .unary op e => do pure (.unary op (← sub e))
      | .binary op a b => do pure (.binary op (← sub a) (← sub b))
      | _ => do
        need (every c.free.unnamed deep (.expr (.mk k s))) "a generic call outside a typed state predicate"
        pure k
    return .mk k s

/-! ## Declarations -/

/-- Read the returned literal against the copy's signature. Its captures are
the parameters of this call, independent of other calls of the same copy. -/
def Ctx.functionBody (c : Ctx) (ls : Locals) (ret : Ty) (f : FnItem) : T Block := do
  let g ← get
  let some k := fnAt g ret | do
    -- Lower early returns before inferring locals. In `let x = f(t)?.value;`
    -- the projection belongs to the success arm and sees its payload type.
    let env ← c.env
    let b := match f.kind, F0.V11.functionBody env ret f with
      | .fn, .mk (.block b) _ => b
      | _, _ => f.body
    body (walk deep) c ls (some ret) b
  let some sig := nth g.fnTypes k | throw "an unknown type of function"
  let .mk [] e s := f.body | throw "expected a returned closure literal"
  need (literal e) "expected a returned closure literal"
  let (value, actual) ← callback (walk deep) c ls (some sig.params) (some sig.ret) e
  need (Nat.beq k actual) "a callback of another type"
  return .mk [] value s

/-- A temporal formula has no ordinary result type. Other functions still
check the declared result, including the signature of a returned closure. -/
private def Ctx.bodyFor (c : Ctx) (env : Env) (ls : Locals) (f : FnItem) : T (FnItem → T Block) := do
  if let .mk (.path ⟨[x], _⟩ []) _ := f.ret then
    if x.text == "Temporal" then return fun item => body (formulaWalk deep) c ls none item.body
  let ret ← lift s!"result of {f.name.text}" (typeOf env depth f.ret)
  return c.functionBody ls ret

/-- The body of a function. Its signature is first-order already. -/
def Ctx.fn (c : Ctx) (f : FnItem) : T FnItem := do
  let env ← c.env
  let ls ← lift s!"parameters of {f.name.text}" (parameters env ⟨c.owner, f⟩)
  let readBody ← c.bodyFor env ls f
  return { f with body := ← readBody f }

/-- The reason of a refusal, with the function that it is about. -/
def inside (x : String) (t : T FnItem) : T FnItem := fun g => match t g with
  | .ok r => .ok r
  | .error e => .error (x ++ ": " ++ e)

/-- Keep a free callback-taking declaration in place. Only its copy has a first-order
signature, so even recursive calls in its body must wait for `drain`. -/
def Free.fn (w : Free) (owner : String) (f : FnItem) : T FnItem :=
  if w.plainFn f || (owner.isEmpty && (w.higher? f.name.text).isSome) then pure f
  else inside f.name.text (Ctx.fn { free := w, owner } f)

/-- The declaration in the place of one of the source. A generic function has none: its copies come at the end. -/
def Free.item (w : Free) : Item → T (Option Item)
  | .fn f => if !f.typeParams.isEmpty then pure none else do return some (.fn (← w.fn "" f))
  | .impl i => do return some (.impl { i with items := ← i.items.mapM (w.fn i.ty.text) })
  | i => pure (some i)

def Free.items (w : Free) : List Item → T (List Item)
  | [] => pure []
  | i :: is => do
    let i ← w.item i
    let is ← w.items is
    return i.toList ++ is

/-- The bodies of the copies. A body may ask for more. -/
def Free.drain (w : Free) : Nat → T (List Item)
  | 0 => throw "too many copies"
  | n + 1 => do
    let g ← get
    match g.pending with
    | [] => return []
    | p :: rest => do
      set { g with pending := rest }
      let f ← inside p.item.name.text (Ctx.fn { free := w, subst := p.subst } p.item)
      let more ← w.drain n
      return .fn f :: more

/-- The variants, the functions that apply them, and the folds. -/
def Gen.made (g : Gen) (s : Span) : Check (List Item) := do
  let types ← g.fnTypes.zipIdx.mapM fun (f, k) => do
    ensure (!f.sites.isEmpty) "a type of function without a closure"
    let cs ← f.sites.mapM (ctorDecl g.env s)
    pure (Item.type ⟨ident s (variantName k), [], .variant cs, s⟩)
  let applies ← g.fnTypes.zipIdx.mapM fun (f, k) => .fn <$> f.apply g.env s k
  let folds ← g.folds.zipIdx.mapM fun (f, h) => .fn <$> f.item g.env s h
  return types ++ applies ++ folds

def modelsOf (m : String) (items : List Item) : List ModelItem :=
  items.filterMap fun | .model x => if x.name.text == m then some x else none | _ => none

def isGeneric : Item → Bool
  | .fn f => !f.typeParams.isEmpty
  | _ => false

/-- What this file asks of a declaration before it reads any body. -/
def Free.admits (w : Free) (types : List String) (i : Item) : Check Unit := do
  ensure ((ofItem i).all (every (fun x => (Specialize.names x).all written) deep)) "a name that no source has"
  match i with
  | .use _ => throw "generic functions or callbacks with imports"
  | .fn f => do
    let ps := f.typeParams.map (·.text)
    ensure (written f.name.text && ps.all written && f.params.all fun | .mk x _ _ => written x.text)
      "a name that no source has"
    if !ps.isEmpty then
      ensure (distinct ps && ps.all fun p => !types.contains p && !builtinTypes.contains p)
        s!"{f.name.text}: a type parameter with the name of a type"
      ensure (!f.isSpec && f.selfParam.isNone && match f.kind with | .fn => true | .action => false)
        s!"{f.name.text}: a generic action or spec function"
      ensure (match f.ret with | .mk (.fnType ..) _ => false | _ => true) s!"{f.name.text}: a closure escapes"
  | .impl i => ensure (i.items.all (·.typeParams.isEmpty)) s!"{i.ty.text}: a generic method"
  | .type t => ensure (written t.name.text) "a name that no source has"
  | .struct s => ensure (written s.name.text) "a name that no source has"
  | .const c => ensure (written c.name.text) "a name that no source has"
  | _ => pure ()
  match i with
  | .fn _ | .impl _ => pure ()
  | i => ensure ((ofItem i).all (every w.first deep)) "a generic function or a callback outside a function"

def checkAll {α} (f : α → Check Unit) : List α → Check Unit
  | [] => .ok ()
  | x :: xs => match f x with
    | .ok _ => checkAll f xs
    | .error e => .error e

/-! ## Effects

An effect, its handlers, `any I` and `type I = H;` stay as they are: `V11Handle` reads them, after this file. But
a function that uses an instance has a closure or a generic call as well, and then the walk needs the types of its
locals. So the types, and nothing else, are read from a view of the file with each handler in the place of its
effect. No declaration of the view gets into the graph. -/

/-- The effects of the file with the handlers that the model binds to them. -/
def boundTo (items : List Item) (es : List ModelEntry) : List (String × String) :=
  es.filterMap fun e => match e.handler? with
    | some (i, h) => if items.any fun
        | .trait t => t.keyword == .effect && t.name.text == i.text
        | _ => false then some (i.text, h.text) else none
    | none => none

/-- The handler in the place of `any I`. -/
def handled (bs : List (String × String)) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | n + 1, .mk k s =>
    let go := handled bs n
    match k with
    | .anyTrait ⟨[x], a⟩ [] => match lookup x.text bs with
      | some h => .mk (.path ⟨[{ x with text := h }], a⟩ []) s
      | none => .mk (.anyTrait ⟨[x], a⟩ []) s
    | .path p ts => .mk (.path p (ts.map go)) s
    | .tuple ts => .mk (.tuple (ts.map go)) s
    | k => .mk k s

/-- A model without its bindings of effects, which the types do not need any more. -/
def unbound (bs : List (String × String)) (x : ModelItem) : ModelItem :=
  if bs.isEmpty then x else { x with entries := x.entries.filter fun e => match e.handler? with
    | some (i, _) => (lookup i.text bs).isNone
    | none => true }

/-- What the types are read from. Without a bound effect it is the file. The name of an effect stands for its
handler, so `I::new(..)` has the type of an instance. -/
def viewOf (bs : List (String × String)) (items : List Item) : List Item :=
  if bs.isEmpty then items else items.map fun
    | .trait t => match lookup t.name.text bs with
      | some h => .type ⟨t.name, [], .alias (app t.span h []), t.span⟩
      | none => .trait t
    | .struct s => .struct { s with fields := s.fields.map fun f => { f with ty := handled bs deep f.ty } }
    | .impl i => match i.traitPath with
      -- The view has no such effect. A handler that the model does not bind gives no type here.
      | some p => .impl (if bs.any (fun (e, h) => texts p == [e] && i.ty.text == h) then { i with traitPath := none }
          else if bs.any (fun (e, _) => texts p == [e]) then { i with traitPath := none, items := [] } else i)
      | none => .impl i
    | .model x => .model (unbound bs x)
    | i => i

/-- The types, constants and signatures that the walk starts from. A constant may not use what this file makes. -/
def start (items : List Item) (x : ModelItem) : Check Env := do
  let bs := boundTo items x.entries
  let items := viewOf bs items
  let x := unbound bs x
  let w := freeOf items
  let plain := items.filterMap fun
    | .fn f => if w.plainFn f then some (Item.fn f) else none
    | .impl i => some (.impl { i with items := i.items.filter w.plainFn })
    | i => some i
  let models := items.filterMap fun | .model x => some x | _ => none
  let es ← F0.Modules.inherited models x models.length
  let env ← match environment plain es with
    | .ok (_, env) => pure env
    | .gap g => throw ("declarations: " ++ gapText g)
    | .stop _ => throw "declarations: a constant"
  let known := items.filter (!isGeneric ·)
  return { env with funcs := callablesOf false known, acts := callablesOf true known }

/-- The specialized graph, and what it was made from. -/
structure Normal where
  /-- The file as the graph names it. -/
  path : String
  /-- The place in the source of each declaration that stays, in order. What follows them is made here. -/
  kept : List Nat
  made : Nat
  instances : List Instance
  /-- Generic functions that no call asks for. Nothing is claimed about them. -/
  idle : List String
  graph : Graph

def keptOf (items : List Item) : List Nat := (items.zipIdx.filter (!isGeneric ·.1)).map (·.2)

def madeName : Item → Option String
  | .fn f => some f.name.text
  | .type t => some t.name.text
  | _ => none

def typeNames (items : List Item) : List String := items.filterMap fun
  | .struct s => some s.name.text
  | .type t => some t.name.text
  | _ => none

/-- Declarations that stay, and those that are made. The last lines look at the result as a whole: every name that
is made is one that no source has, the copies are the instances, and no function has too many. -/
def Free.run (w : Free) (items : List Item) : T (List Item × List Item) := do
  let stay ← w.items items
  let copies ← w.drain 4096
  let g ← get
  let made := (← check (g.made default)) ++ copies
  need (made.all fun i => (madeName i).any (!written ·)) "a made name that a source could have"
  need (copies.filterMap madeName == g.instances.map (·.name)) "a copy without its instance"
  need (w.generics.all fun f => Nat.ble (g.instances.countP (·.function == f.name.text)) maxInstances)
    "too many copies"
  return (stay, made)

def specialize (g : Graph) (m : String) : Check Normal := do
  if g.files.all plainFile then
    return ⟨g.entry, [], 0, [], [], g⟩
  let [f] := g.files | throw "generic functions or callbacks in several files"
  let [x] := modelsOf m f.ast.items | throw "no such model"
  let w := freeOf f.ast.items
  ensure (distinct (w.generics.map (·.name.text) ++ w.plain)) "a function declared twice"
  checkAll (w.admits (typeNames f.ast.items)) f.ast.items
  let env ← start f.ast.items x
  let ((stay, made), gen) ← (w.run f.ast.items).run { env }
  return {
    path := f.path, kept := keptOf f.ast.items, made := made.length, instances := gen.instances
    idle := (w.generics.map (·.name.text)).filter fun x => !gen.instances.any (·.function == x)
    graph := { g with files := [{ f with ast := ⟨stay ++ made⟩ }] } }

end F0.V11.Specialize
