import SemValue
import SemActionTypes

/-!
# Reading the selected model (#531)

The declarations the semantics needs, read directly from the entry unit of the graph: atom
domains bound by the model, variant constructors, constants with their values, the state
struct and its impl, top-level functions, and the model's init, next, assumption, invariant
and deadlock entries. A shape this slice does not read is a gap, never a fault.
-/

namespace SourceSem
open Surface

/-- An effect interface bound by the model (`type I = H;`) to a handler struct, with the
handler's implementation of the interface. -/
structure EffectBinding where
  iface : TraitItem
  struct : StructItem
  ops : List FnItem

structure Frame where
  unit : String
  domains : List (String × List String)
  variants : List (String × List String)
  /-- Variant declarations with their constructors' payloads. -/
  ctors : List (String × List CtorDecl)
  /-- Type aliases `type R = T;`, by name, for ranges and action results. -/
  aliases : List (String × TypeExpr)
  /-- Top-level `const` items in declaration order, with the entry position and value of
  the model binding. -/
  consts : List (String × Nat × Expr)
  /-- The declared type of every top-level `const`. -/
  constTys : List (String × TypeExpr)
  state : StructItem
  methods : List FnItem
  functions : List FnItem
  init : FnItem
  next : FnItem
  /-- Assumption occurrences, repeats kept. -/
  assumptions : List (Scope.RequestOcc × FnItem)
  /-- Invariant occurrences, duplicates kept. -/
  requests : List (Scope.RequestOcc × FnItem)
  deadlock : Scope.DeadlockPolicy
  /-- The effect interfaces the model binds, by interface name (effects pilot). -/
  bound : List (String × EffectBinding) := []

def bare : Expr → Option Ident
  | .mk (.path ⟨[x], _⟩) _ => some x
  | _ => none

def pair : Expr → Option (Ident × Ident)
  | .mk (.path ⟨[o, m], _⟩) _ => some (o, m)
  | _ => none

def exprSpan : Expr → Span
  | .mk _ s => s

def entryItems (g : Graph) : Res (String × List Item) :=
  match g.files with
  | [f] => .ok (f.path, f.ast.items)
  | _ => .gap (.frame "one entry unit, no imports")

def selectModel (m : String) (items : List Item) : Res ModelItem :=
  match items.filterMap (fun | .model x => if x.name.text = m then some x else none | _ => none) with
  | [x] => if x.base.isNone then .ok x else .gap (.frame "model base")
  | _ => .gap (.name m)

def opt {α} (why : String) : Option α → Res α
  | some a => .ok a
  | none => .gap (.frame why)

def readList : Expr → Res (List Expr)
  | .mk (.seq xs) _ => .ok xs
  | .mk (.set xs) _ => .ok xs
  | e => .gap (.construct "list" (exprSpan e))

def mapM' {α β} (f : α → Res β) : List α → Res (List β)
  | [] => .ok []
  | a :: as => do let b ← f a; let bs ← mapM' f as; pure (b :: bs)

def indexed {α} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, a :: as => (i, a) :: indexed (i + 1) as

/-- Entries the model sets with `key = value`, first occurrence, with its entry position. -/
def settingAt (es : List ModelEntry) (key : String) : Option (Nat × Expr × Span) :=
  (indexed 0 es).findSome? fun | (j, .set k v s) => if k.text = key then some (j, v, s) else none | _ => none

def setting (es : List ModelEntry) (key : String) : Option (Expr × Span) :=
  (settingAt es key).map (·.2)

def keys : List String := ["init", "next", "assumptions", "invariants", "deadlock"]

/-- Every model entry is one this slice reads: atom domains, `const` bindings, and each of
the keys above at most once. Anything else is a gap, never silently dropped. -/
def entriesRead (es : List ModelEntry) : Res Unit :=
  let sets := es.filterMap fun | .set k _ _ => some k.text | _ => none
  match es.find? (fun
      | .atoms .. | .const .. => false
      | .set k _ _ => k.text ∉ keys
      | e@(.type ..) => e.handler?.isNone
      | _ => true) with
  | some _ => .gap (.frame "model entry")
  | none => if sets.eraseDups.length = sets.length then .ok () else .gap (.frame "repeated key")

/-- The default Rust build checks all declarations before resolving effects
(lower.rs, F0014). An impl's own type parameters do not make its methods
generic. Stored and derived ghost fields both retain the leading `#`. -/
def defaultFeatureIssue : Item → Option String
  | .fn f => checkFn f
  | .impl i => i.items.findSome? checkFn
  | .struct s =>
    if s.fields.any (·.name.text.startsWith "#") || s.derived.any (·.name.text.startsWith "#")
    then some "unsupported ghost fields" else none
  | _ => none
where
  checkFn (f : FnItem) : Option String :=
    if f.typeParams.isEmpty then none else some "unsupported generic functions"

/-- Check declaration shape before selecting a model. Only methods can
declare a receiver, and only plain traits can declare laws. -/
def itemsRead (items : List Item) : Res Unit :=
  match items.find? (fun
      | .const _ | .type _ | .struct _ | .impl _ | .model _ => false
      | .fn f => f.selfParam.isSome
      | .trait t => t.keyword != .effect || !t.laws.isEmpty
      | _ => true) with
  | some item => .gap (.frame (match item with
      | .fn f => "handle discipline: receiver on a free callable " ++ f.name.text
      | .trait t => if t.keyword == .effect then "handle discipline: law on effect " ++ t.name.text
                    else "declaration"
      | _ => "declaration"))
  | none => .ok ()

def isNat (t : TypeExpr) : Bool :=
  match t with
  | .mk (.path ⟨[x], _⟩ []) _ => x.text = "Nat"
  | _ => false

/-- The expressions directly inside an expression, one arm per expression constructor and
no default, so a new constructor cannot be skipped silently. -/
def stmtExprs : Stmt → List Expr
  | .let_ _ _ e _ | .require e _ | .requireLet _ e _ => [e]

def blockExprs : Block → List Expr
  | .mk ss t _ => ss.flatMap stmtExprs ++ [t]

def binderExprs : Binder → List Expr
  | .mk _ (.in_ e) _ => [e]
  | .mk _ (.type _) _ => []

def children : ExprKind → List Expr
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .path _
  | .genericPath _ _ _ | .selfValue | .hole => []
  | .tuple xs | .set xs | .seq xs => xs
  | .setOf v bs f | .seqOf v bs f => v :: bs.flatMap binderExprs ++ f.toList
  | .map es => es.flatMap fun (a, b) => [a, b]
  | .mapOf k v bs => k :: v :: bs.flatMap binderExprs
  | .struct _ _ fs base => fs.filterMap (·.2) ++ base.toList
  | .call c args => c :: args.map fun | .mk _ v => v
  | .method r _ args => r :: args.map fun | .mk _ v => v
  | .field b _ | .component b _ _ | .unary _ b | .try_ b => [b]
  | .index a b | .binary _ a b | .range a b _ => [a, b]
  | .if_ c t o => c :: blockExprs t ++ o.toList
  | .match_ e arms => e :: arms.map fun | .mk _ b _ => b
  | .guardedMatch e arms => e :: arms.flatMap fun | (.mk _ b _, g) => b :: g.toList
  | .block b | .within _ b => blockExprs b
  | .quant _ bs b => bs.flatMap binderExprs ++ blockExprs b
  | .any bs (.arms as) => bs.flatMap binderExprs ++ as
  | .any bs (.block b) => bs.flatMap binderExprs ++ blockExprs b
  | .random _ e b => e :: blockExprs b
  | .closure _ b | .lambda _ _ _ b => [b]

/-- What is wrong with a record literal, if anything: it must name the state struct, write
no field twice, name only declared fields, and write every field unless it spreads a base. -/
def recordIssue (st : StructItem) (p : Path) (fs : List (Ident × Option Expr)) (base : Option Expr) :
    Option String :=
  let names := fs.map (·.1.text)
  let declared := st.fields.map (·.name.text)
  let named := match p.segments with
    | [x] => x.text == "Self" || x.text == st.name.text
    | _ => false
  if !named then some "record type"
  else if names.eraseDups.length ≠ names.length then some "field given twice"
  else if names.any (· ∉ declared) then some "unknown field"
  else if base.isNone ∧ declared.any (· ∉ names) then some "missing field"
  else none

/-- The first ill-formed record literal anywhere in an expression. The Rust checker rejects
the whole file for one, reached or not. -/
def recordGap (st : StructItem) : Nat → Expr → Option Gap
  | 0, _ => some .fuel
  | n + 1, .mk k s =>
    let here := match k with
      | .struct p _ fs base => (recordIssue st p fs base).map (Gap.construct · s)
      | _ => none
    here.orElse fun _ => (children k).findSome? (recordGap st n)

def Ident.lookup {α} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, a) :: rest => if x = y then some a else Ident.lookup x rest

/-! ## Handle discipline (effects pilot)

An instance is linear: an operation consumes the instance it runs on and returns the next
one, which must go back where the consumed one came from. The Rust lowering enforces this
rule. The source semantics admits only an explicit grammar of instance shapes, and refuses
every other method body of a model that binds an effect.

An action's body is statements and a tail.

* A statement is `require e` with `e` pure, or a `let` of one of these:
  - a consuming operation `R.op(args)`, with positional pure `args`, on a receiver `self.F` (a field `any I`),
    `self.F[k]` (a table of `any I`, with `k` a parameter no `let` has rebound), or a live
    local instance. It consumes the receiver, which is never consumed twice. The pattern is
    `x` when the interface declares the operation to return `Self`, and `(x, y)` when it
    returns a pair; `x` is the returned instance, with the consumed one's origin;
  - the declared constructor `I::new()`, only in a method not reachable from `next`.
    The pattern is `x`, a fresh instance of `I`;
  - `x`, a live local instance, moved to the pattern's one name;
  - a pure expression.

  No pattern names a name twice, or rebinds an instance name or a key an instance was taken
  at. After an operation, no statement is a `require` and no `let` value calls `one_of`.
* The tail is one of these:
  - a record literal whose base, if any, is `..self`. A field that holds instances gets a live
    instance `x`, or `F: self.F.update(k, x)`, or `{k -> x for k: T}` (one binder over a
    type, whose name is the key); any other field gets a
    pure value. Every live instance is placed exactly once: back at its origin (`F: x` for
    `self.F`, `F: self.F.update(k, x)` at the key it was taken from), or, if fresh, in an
    instance field or a whole table of the same interface;
  - `self`, `self.m(args)` with pure arguments, or `any` arms and blocks of these, with no
    live instance.
* A pure expression names no instance, no handle field of `self`, no `self` as a value, no
  operation of a bound interface, no record literal, and no construct this check does not
  look inside. Calls on `self` must resolve to functions of its owner, including derived fields.
* A function touches no instance. Borrowed operations are reads, even if declared
  `action`. The pilot does not evaluate reads through an instance and refuses them.
* No parameter of a method or function has a type that names the state, a handler struct or
  an interface.
* Check interface declarations and callable names even without a binding. Each operation
  of a bound interface is implemented with the same kind, `spec` flag, `self`,
  parameter types and result type (`conformance`).
* Each state field is typed `any I`, `Map<K, any I>`, or neither, with no instance or handler
  struct inside `K` or the field's type; each handler struct field holds no instance.
-/

inductive Origin where
  | field (f : String)
  | key (f k : String)
  | fresh
  deriving DecidableEq

def ifaceOf (bound : List String) : TypeExpr → Option String
  | .mk (.anyTrait ⟨[i], _⟩ []) _ => if i.text ∈ bound then some i.text else none
  | _ => none

def plainIfaces (bound : List String) (st : StructItem) : List (String × String) :=
  st.fields.filterMap fun d => (ifaceOf bound d.ty).map fun i => (d.name.text, i)

def keyedIfaces (bound : List String) (st : StructItem) : List (String × String) :=
  st.fields.filterMap fun d => match d.ty with
    | .mk (.path ⟨[m], _⟩ [_, v]) _ => if m.text = "Map" then (ifaceOf bound v).map fun i => (d.name.text, i) else none
    | _ => none

def selfField : Expr → Option String
  | .mk (.field (.mk .selfValue _) f) _ => some f.text
  | _ => none

def localName : Expr → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

/-- A name, `_`, or a tuple of these: a pattern that always matches. -/
def irrefutable : Pattern → Bool
  | .mk (.path ⟨[_], _⟩) _ | .mk .wild _ => true
  | .mk (.tuple ps) _ => ps.all fun
    | .mk (.path ⟨[_], _⟩) _ | .mk .wild _ => true
    | _ => false
  | _ => false

/-- What an expression names: `self.f` for a field of `self`, `self().m` for a call of a
method on `self`, `self` for `self` as a value, `x` for a local, `A::b` for a longer path, and
`?` for a construct this check does not look inside: record literals, `any`, nested `require`s
and refutable `let`s included. A call of `one_of` shows as the name `one_of`. `self` as the receiver of a
field or method is not a value. The caller decides which calls on `self` are allowed. -/
def mentions (allowed : String → Nat → Bool) : Nat → Expr → List String
  | 0, _ => ["?"]
  | n + 1, .mk k _ =>
    let go := mentions allowed n
    let blk : Block → List String := fun
      | .mk ss t _ => (ss.flatMap fun
          | .let_ p _ e _ => (if irrefutable p then [] else ["?"]) ++ go e
          | .require e _ | .requireLet _ e _ => "?" :: go e) ++ go t
    let dom : Binder → List String := fun
      | .mk _ (.in_ e) _ => go e
      | .mk _ (.type _) _ => []
    let args : List Arg → List String := fun as => as.flatMap fun | .mk _ v => go v
    match k with
    | .bool _ | .int _ | .hole => []
    | .selfValue => ["self"]
    | .path ⟨[x], _⟩ => [x.text]
    | .path ⟨s :: segs, _⟩ => [segs.foldl (fun acc t => acc ++ "::" ++ t.text) s.text]
    | .path ⟨[], _⟩ => ["?"]
    | .field (.mk .selfValue _) f => ["self." ++ f.text]
    | .method (.mk .selfValue _) m as =>
        (if allowed m.text as.length then "self()." ++ m.text else "?") :: args as
    | .field a _ | .unary _ a | .component a _ _ => go a
    | .tuple xs | .set xs | .seq xs => xs.flatMap go
    | .binary _ a b | .index a b | .range a b _ => go a ++ go b
    | .mapOf a b bs => go a ++ go b ++ bs.flatMap dom
    | .map es => es.flatMap fun (a, b) => go a ++ go b
    | .if_ c t o => go c ++ blk t ++ (o.map go).getD []
    | .block b => blk b
    | .method r _ as => go r ++ args as
    | .call c as => go c ++ args as
    | .quant _ bs b => bs.flatMap dom ++ blk b
    -- A choice is never pure, but the calls inside it still count for `selfCalls`.
    | .any bs (.arms as) => "?" :: bs.flatMap dom ++ as.flatMap go
    | .any bs (.block b) => "?" :: bs.flatMap dom ++ blk b
    | _ => ["?"]

/-- What the discipline knows inside one body. -/
structure HCtx where
  bound : List String
  /-- The fields holding one instance, and the tables of instances, with their interfaces. -/
  plainI : List (String × String)
  keyedI : List (String × String)
  methods : List FnItem
  /-- Look up the declaration before deciding whether a call consumes a slot. -/
  operations : List (String × TraitMethod)
  restricted : List String
  blocking : List (String × String)

def HCtx.operation (c : HCtx) (i op : String) : Option TraitMethod :=
  (c.operations.find? fun (j, t) => j == i && t.name.text == op).map Prod.snd

def HCtx.plain (c : HCtx) : List String := c.plainI.map (·.1)
def HCtx.keyed (c : HCtx) : List String := c.keyedI.map (·.1)

/-- A call on self requires a unique declaration on this owner. A derived
field and an action of the same name must not mask one another. -/
def HCtx.resolves (c : HCtx) (kind : FnKind) (name : String) (arity : Nat) : Bool :=
  match c.methods.filter (·.name.text == name) with
  | [f] => f.kind == kind && f.selfParam.isSome && f.params.length == arity
  | _ => false

def HCtx.forBody (c : HCtx) (f : FnItem) : HCtx :=
  if f.selfParam.isSome then c else { c with methods := [] }

structure Handles where
  /-- Every instance bound so far, with its origin. -/
  insts : List (String × Origin) := []
  /-- What has been consumed: instance names, and `self.F` or `self.F[k]`. -/
  used : List String := []
  /-- The parameters no `let` has rebound: what may be a key. -/
  keyable : List String := []
  /-- The keys instances were taken at. -/
  keys : List String := []
  /-- Each instance's interface. -/
  ifaces : List (String × String) := []
  /-- Whether an operation has run: from then on nothing may fail or choose. -/
  committed : Bool := false

def Handles.live (hs : Handles) : List (String × Origin) := hs.insts.filter (·.1 ∉ hs.used)

def pureE (c : HCtx) (hs : Handles) (e : Expr) : Bool :=
  (mentions (c.resolves .fn) 256 e).all fun x =>
    x ≠ "?" && x ≠ "self" && !((c.plain ++ c.keyed).any fun f => x = "self." ++ f) &&
      !(hs.insts.any (·.1 = x)) &&
      !(c.restricted.any fun i => x.startsWith (i ++ "::")) &&
      !(hs.committed && x = "one_of")

/-- The names a `let` pattern binds, if it is a name or a tuple of names. -/
def patternNames : Pattern → Option (List String)
  | .mk (.path ⟨[x], _⟩) _ => some [x.text]
  | .mk (.tuple ps) _ => ps.foldr (fun p acc => match p, acc with
      | .mk (.path ⟨[x], _⟩) _, some xs => some (x.text :: xs)
      | _, _ => none) (some [])
  | _ => none

def refuse {α} : Except String α := .error "unsupported use of an instance"

def letHandles (c : HCtx) (mayMake : Bool) (hs : Handles) (p : Pattern) (e : Expr) :
    Except String Handles :=
  match patternNames p with
  | none => refuse
  | some xs =>
  if xs.eraseDups.length ≠ xs.length then refuse else
  if xs.any fun x => hs.insts.any (·.1 = x) || x ∈ hs.keys then .error "instance name rebound" else
  -- An operation's receiver: `self.F`, `self.F[k]` or a live local instance.
  let receiver : Expr → Option (String × Origin × List String × String) := fun r =>
    match selfField r, r with
    | some f, _ => (Ident.lookup f c.plainI).map fun i => ("self." ++ f, .field f, [], i)
    | none, .mk (.index b k) _ => match selfField b, localName k with
      | some f, some kx => match Ident.lookup f c.keyedI with
        | some i => if kx ∈ hs.keyable then
            some ("self." ++ f ++ "[" ++ kx ++ "]", .key f kx, [kx], i) else none
        | none => none
      | _, _ => none
    | none, _ => match localName r, localName r >>= (Ident.lookup · hs.ifaces) with
      | some y, some i => (Ident.lookup y hs.insts).map fun o => (y, o, [], i)
      | _, _ => none
  let consume (key : String) (o : Origin) (ks : List String) (i : String) (op : Bool) :
      Except String Handles :=
    if key ∈ hs.used then .error ("instance used twice: " ++ key) else
    if xs.any (· ∈ ks) then .error "instance name rebound" else
    match xs with
    | x :: _ =>
        .ok { hs with insts := (x, o) :: hs.insts, used := key :: hs.used, keys := ks ++ hs.keys,
                      keyable := hs.keyable.filter (· ∉ xs), ifaces := (x, i) :: hs.ifaces,
                      committed := hs.committed || op }
    | [] => refuse
  let bare := match p with | .mk (.path _) _ => true | _ => false
  let pureLet : Except String Handles :=
    if pureE c hs e then .ok { hs with keyable := hs.keyable.filter (· ∉ xs) }
    else if pureE c { hs with committed := false } e then
      .error "`one_of` after an operation"
    else refuse
  match e with
  | .mk (.method r op as) _ =>
    match receiver r with
    | some (key, o, ks, i) =>
      match c.operation i op.text with
      | none => refuse
      | some t =>
        let pair := match t.ret with | .mk (.tuple _) _ => true | _ => false
        if t.selfParam.isNone then .error "constructor called on an instance"
        else if t.selfParam.any (·.mode == .borrow) then .error "borrowed read in an action"
        else if hs.committed && (i, op.text) ∈ c.blocking then .error "operation may block after commitment"
        else if as.length != t.params.length || !(as.all fun | .mk label v => label.isNone && pureE c hs v)
          then refuse
        else if (pair && xs.length = 2 && !bare) || (!pair && bare) then consume key o ks i true
        else .error "operation result bound with the wrong shape"
    | none => pureLet
  | .mk (.call (.mk (.path ⟨[i, op], _⟩) _) []) _ =>
    if i.text ∈ c.bound ∧ op.text = "new" then
      if !mayMake then .error "instance made outside init" else
      if hs.committed && (i.text, op.text) ∈ c.blocking then .error "operation may block after commitment" else
      if !(c.operation i.text op.text).any (fun t => t.selfParam.isNone && t.params.isEmpty)
        then .error "expected a nullary constructor" else
      match xs with
      | [x] => .ok { hs with insts := (x, .fresh) :: hs.insts, keyable := hs.keyable.filter (· ≠ x),
                             ifaces := (x, i.text) :: hs.ifaces }
      | _ => refuse
    else pureLet
  | .mk (.path ⟨[y], _⟩) _ =>
    match Ident.lookup y.text hs.insts, Ident.lookup y.text hs.ifaces, xs with
    | some o, some i, [_] => consume y.text o [] i false
    | some _, _, _ => refuse
    | none, _, _ => pureLet
  | _ => pureLet

inductive Place where
  | plain
  | key (k : String)
  | all
  deriving DecidableEq

/-- Where a tail record field puts an instance, if it puts one: `(x, field, place)`. `none`
inside means the field's value is not an instance shape. -/
def placement (c : HCtx) (hs : Handles) (n : String) (e : Expr) : Option (String × String × Place) :=
  let isLive := fun x => (Ident.lookup x hs.insts).isSome
  match e with
  | .mk (.path ⟨[x], _⟩) _ => if isLive x.text then some (x.text, n, .plain) else none
  | .mk (.method b u [.mk none k, .mk none v]) _ =>
    match selfField b, localName k, localName v with
    | some f, some kx, some x =>
      if u.text = "update" ∧ f = n ∧ f ∈ c.keyed ∧ isLive x then some (x, f, .key kx) else none
    | _, _, _ => none
  | .mk (.mapOf k v [.mk (.mk (.path ⟨[b], _⟩) _) (.type _) _]) _ =>
    match localName k, localName v with
    | some kx, some x => if kx = b.text ∧ isLive x then some (x, n, .all) else none
    | _, _ => none
  | _ => none

def placedOk (c : HCtx) (hs : Handles) : String × String × Place → Bool
  | (x, f, pl) => match Ident.lookup x hs.insts, pl with
    | some (.field g), .plain => f = g
    | some (.key g k), .key kx => f = g && k = kx
    | some .fresh, .plain => (Ident.lookup x hs.ifaces).any (fun i => Ident.lookup f c.plainI == some i)
    | some .fresh, .all => (Ident.lookup x hs.ifaces).any (fun i => Ident.lookup f c.keyedI == some i)
    | _, _ => false

/-- A tail with no live instance that yields a state: `self`, an action call with pure
arguments, or `any` arms and blocks of these. -/
def stateTail (c : HCtx) (hs : Handles) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ =>
    let dom := fun (b : Binder) => match b with
      | .mk _ (.in_ e) _ => pureE c hs e
      | .mk _ (.type _) _ => true
    match k with
    | .selfValue => true
    | .method (.mk .selfValue _) m as =>
      c.resolves .action m.text as.length &&
        as.all fun | .mk label v => label.isNone && pureE c hs v
    | .any bs (.arms as) => bs.all dom && as.all (stateTail c hs n)
    | .any bs (.block (.mk [] t _)) => bs.all dom && stateTail c hs n t
    | .block (.mk [] t _) => stateTail c hs n t
    | _ => false

def blockHandles (c : HCtx) (params : List String) (mayMake : Bool) : Block → Option String
  | .mk ss t _ =>
    let step := fun (acc : Except String Handles) (st : Stmt) => match acc, st with
      | .ok hs, .let_ p _ e _ => letHandles c mayMake hs p e
      | .ok hs, .require e _ =>
        if hs.committed then .error "a `require` after an operation"
        else if pureE c hs e then .ok hs else refuse
      | .ok _, _ => refuse
      | acc, _ => acc
    match ss.foldl step (.ok { keyable := params }) with
    | .error w => some w
    | .ok hs0 =>
      let hs := { hs0 with insts := hs0.live }
      match t with
      | .mk (.struct _ _ fs base) _ =>
        if !(match base with | some (.mk .selfValue _) | none => true | _ => false) then
          some "unsupported use of an instance"
        else
        let vals := fs.map fun (n, e) => (n.text, e.getD (.mk (.path ⟨[n], n.span⟩) n.span))
        let places := vals.filterMap fun (n, e) => placement c hs n e
        let inst := c.plain ++ c.keyed
        if !(vals.all fun (n, e) => if n ∈ inst then (placement c hs n e).isSome else pureE c hs0 e) then
          some "unsupported use of an instance"
        else if !(places.all (placedOk c hs)) then some "instance put in the wrong place"
        else if !(hs.insts.all fun (x, _) => (places.filter (·.1 = x)).length = 1) then
          some "instance not put back exactly once"
        else none
      | _ =>
        if !hs.insts.isEmpty then some "instance not put back exactly once"
        else if stateTail c hs0 64 t then none
        else some "unsupported use of an instance"

/-- The methods `self` calls from a body. -/
def selfCalls (f : FnItem) : List String :=
  (mentions (fun _ _ => true) 256 (.mk (.block f.body) f.span)).filterMap fun x =>
    if x.startsWith "self()." then some (x.drop 7).toString else none

/-- The methods reachable from `next` by calls on `self`. -/
def stepReach (methods : List FnItem) (next : String) : List String :=
  let grow := fun (acc : List String) =>
    acc ++ (acc.flatMap fun m => (methods.find? (·.name.text = m)).map selfCalls |>.getD []).filter (· ∉ acc)
  (List.range (methods.length + 1)).foldl (fun acc _ => grow acc |>.eraseDups) [next]

/-- A parameter type that holds no instance and no state: it names none of `bad`, and is no
`any` type and no function type. -/
def typeOk (bad : List String) : Nat → TypeExpr → Bool
  | 0, _ => false
  | n + 1, .mk k _ => match k with
    | .path ⟨segs, _⟩ args => segs.all (fun s => s.text ∉ bad) && args.all (typeOk bad n)
    | .tuple ts => ts.all (typeOk bad n)
    | .range _ _ _ => true
    | _ => false

/-- Compare the syntax, ignoring spans, as in Rust's signature comparison. In particular
the unary expression `-0` and the literal `0` have different shapes. -/
def boundKey : Expr → Option String
  | .mk (.int n) _ => some ("int " ++ toString n)
  | .mk (.unary .neg (.mk (.int n) _)) _ => some ("neg " ++ toString n)
  | .mk (.path ⟨[x], _⟩) _ => some ("name " ++ x.text)
  | _ => none

/-- A type as a string, with `Self` and each of `selfs` written `Self`, or `none` for a type
this check does not compare. -/
def tyKey (selfs : List String) : Nat → TypeExpr → Option String
  | 0, _ => none
  | n + 1, .mk k _ =>
    let all := fun (ts : List TypeExpr) =>
      ts.foldr (fun t acc => match tyKey selfs n t, acc with
        | some a, some b => some (a :: b) | _, _ => none) (some [])
    match k with
    | .path ⟨[x], _⟩ [] => some (if x.text = "Self" ∨ x.text ∈ selfs then "Self" else x.text)
    | .path ⟨segs, _⟩ args =>
      (all args).map fun a => segs.foldl (fun acc t => acc ++ "." ++ t.text) "" ++ "<" ++
        a.foldl (fun acc t => acc ++ "," ++ t) "" ++ ">"
    | .tuple ts => (all ts).map fun a => "(" ++ a.foldl (fun acc t => acc ++ "," ++ t) "" ++ ")"
    | .range lo hi inc => match boundKey lo, boundKey hi with
      | some a, some b => some (a ++ (if inc then "..=" else "..") ++ b)
      | _, _ => none
    | _ => none

/-- Whether a trait method is a read: `&self`. -/
def isRead (t : TraitMethod) : Bool := t.selfParam.any (·.mode == .borrow)

/-- What is wrong with an effect interface's declaration, if anything, as the Rust checker
reads it: no two operations share a name; a read gives no instance; any other operation is an
`action` and not `spec`; one without `self` returns `Self`, and one with `self` returns `Self`
or `(Self, T)`. In the interface, only `Self` and its own name mean `Self`. -/
def declCheck (iface : TraitItem) : Option String :=
  let names := iface.items.map (·.name.text)
  let isSelf := fun (t : TypeExpr) => tyKey [iface.name.text] 64 t == some "Self"
  if names.eraseDups.length ≠ names.length then some "two operations of an interface share a name"
  else iface.items.findSome? fun t =>
    if isRead t then
      if typeOk ["Self", iface.name.text] 64 t.ret then none
      else some ("a read that gives an instance: " ++ t.name.text)
    else if t.kind != FnKind.action || t.isSpec then some ("an operation that is not an action: " ++ t.name.text)
    else match t.selfParam, t.ret with
      | none, r => if isSelf r then none else some ("a constructor that does not return Self: " ++ t.name.text)
      | some _, r =>
        if isSelf r then none else match r with
        | .mk (.tuple [a, _]) _ => if isSelf a then none
          else some ("an operation that returns neither Self nor Self and a result: " ++ t.name.text)
        | _ => some ("an operation that returns neither Self nor Self and a result: " ++ t.name.text)

/-- What is wrong with an implementation, if anything: each operation of the interface must
be implemented with the same kind, `spec` flag, `self` (borrowed for a read), parameter types
and result type, reading the interface's name as `Self` in the interface and the handler's name
as `Self` in the implementation. -/
def conformance (handler : String) (iface : TraitItem) (ops : List FnItem) : Option String :=
  let mine := tyKey [handler] 64
  let want := tyKey [iface.name.text] 64
  iface.items.findSome? fun t =>
    match ops.find? (·.name.text = t.name.text) with
    | none => some ("an operation not implemented: " ++ t.name.text)
    | some f =>
      if f.kind == t.kind && f.isSpec == t.isSpec && f.selfParam.isSome == t.selfParam.isSome &&
          (!isRead t || f.selfParam.any (·.mode == .borrow)) &&
          f.params.length == t.params.length &&
          (f.params.zip t.params).all (fun (pf, pt) => match pf, pt with
            | Param.mk _ a _, Param.mk _ b _ => (mine a).isSome && mine a == want b) &&
          (mine f.ret).isSome && mine f.ret == want t.ret then none
      else some ("an operation implemented with another signature: " ++ t.name.text)

/-- A body keeps its source owner even if no model selects or calls it.
The receiver is a property of the callable, not of the enclosing impl. -/
inductive BodySite where
  | free
  | method (block : ImplItem)
  | derived (st : StructItem)

def BodySite.owner : BodySite → Option String
  | .free => none
  | .method i => some i.ty.text
  | .derived s => some s.name.text

structure CallableBody where
  site : BodySite
  fn : FnItem

/-- The source side of `fn_items`. Keep templates here too, so exclusions
are explicit. Trait methods have only signatures. `itemsRead` refuses laws,
plain traits, tests and already-lowered interface items. -/
def itemBodies : Item → List CallableBody
  | .fn f => [⟨.free, f⟩]
  | .impl i => i.items.map (⟨.method i, ·⟩)
  | .struct s => s.derived.map (⟨.derived s, ·⟩)
  | .trait _ | .interface _ | .const _ | .type _ | .model _ | .test _ | .use _ | .spec _ => []

def bodyInventory (items : List Item) := items.flatMap itemBodies

/-- In the single entry unit, `none` is the free-function namespace. Rust lifts
monomorphic effect implementations onto their owner and treats derived fields as
methods (F0012). The pilot conservatively uses the owner for every impl. -/
abbrev CallableKey := Option String × String

def callableKeys (items : List Item) : List CallableKey :=
  (bodyInventory items).filterMap fun b =>
    if b.site.owner.isNone && !b.fn.typeParams.isEmpty then none
    else some (b.site.owner, b.fn.name.text)

/-- Return the first key whose second occurrence has been reached. Each
namespace starts with its own empty list. -/
def firstDuplicate {α : Type} [DecidableEq α] (seen : List α) : List α → Option α
  | [] => none
  | k :: ks => if k ∈ seen then some k else firstDuplicate (k :: seen) ks

/-- Report the first redeclaration in source order, as in `declare_unit_callables`. -/
def duplicateCallable (seen keys : List CallableKey) : Option String :=
  (firstDuplicate seen keys).map fun
    | (none, name) => "a function defined twice: " ++ name
    | (some owner, name) => "a method defined twice: " ++ owner ++ "::" ++ name

/-- Rust lifts local monomorphic effects into a separate interface map.
Generic effects stay in the trait registry and share names with types. -/
def localInterfaces (items : List Item) : List TraitItem :=
  items.filterMap fun
    | .trait t => if t.keyword == .effect && t.typeParams.isEmpty then some t else none
    | _ => none

/-- Refuse repeated names before selecting a handler. Rust keeps the last
declaration in its map, while list lookup would pick the first. -/
def checkedInterfaces (items : List Item) : Res (List TraitItem) :=
  let effects := localInterfaces items
  match firstDuplicate [] (effects.map (·.name.text)) with
  | some name => .gap (.frame ("handle discipline: duplicate effect interface " ++ name))
  | none => .ok effects

/-- One list per namespace in the single entry unit. Stored and derived
fields share one per struct. Each generic effect has its own member list.
An effect signature's labels do not bind locals. Its implementation does.
Check generic declarations eagerly since this frame does not specialize them. -/
def declarationScopes (items : List Item) (es : List ModelEntry) : List (String × List String) :=
  let types := items.filterMap fun
    | .struct s => some s.name.text
    | .type t => some t.name.text
    | .trait t => if t.typeParams.isEmpty then none else some t.name.text
    | _ => none
  let constants := items.filterMap fun | .const c => some c.name.text | _ => none
  let bindings := es.filterMap fun | .const n .. => some n.text | _ => none
  let params := fun (f : FnItem) =>
    let receiver := if f.selfParam.isSome then ["self"] else []
    ("parameter", receiver ++ f.params.map fun | .mk n _ _ => n.text)
  let fields := fun (ds : List FieldDecl) => ds.map (·.name.text)
  [("type", types), ("constant", constants), ("model constant", bindings)] ++
    items.flatMap fun
      | .struct s =>
          [("type parameter", s.typeParams.map (·.text)),
           ("field", fields s.fields ++ s.derived.map (·.name.text))]
      | .type t =>
          ("type parameter", t.typeParams.map (·.text)) ::
            match t.def_ with
            | .variant cs =>
                ("constructor", cs.map (·.name.text)) ::
                  cs.filterMap fun c => match c.payload with
                    | .named ds => some ("field", fields ds)
                    | _ => none
            | _ => []
      | .trait t =>
          if t.typeParams.isEmpty then [] else
            [("operation", t.items.map (·.name.text)), ("type parameter", t.typeParams.map (·.text))]
      | .impl i => i.items.map params
      | .fn f => [params f]
      | _ => []

def duplicateDeclaration (items : List Item) (es : List ModelEntry) : Option String :=
  (declarationScopes items es).findSome? fun (kind, names) =>
    (firstDuplicate [] names).map fun n => kind ++ " " ++ n ++ " is declared twice"

/-- Rust stamps methods on these owners at use (lower/pure_impls.rs).
Temporal and Fairness are also reserved, but have no such impls. -/
def builtinImplHeads : List String := ["Bool", "Int", "Nat", "Option", "Set", "Seq", "Map"]

def reservedType : Item → Option String
  | .struct s => check s.name s.typeParams
  | .type t => check t.name t.typeParams
  | _ => none
where
  check (name : Ident) (params : List Ident) : Option String :=
    if params.isEmpty && name.text ∈ "Temporal" :: "Fairness" :: builtinImplHeads
    then some name.text else none

/-- Rust keeps parameterized blocks out of the concrete callable table
(`fn_items`). Neither the state nor a selected handler is generic here. -/
def concreteImpl (i : ImplItem) : Bool :=
  i.typeParams.isEmpty && i.traitArgs.isEmpty && i.tyArgs.isEmpty

/-- Check even unselected blocks. Only an argument-free local interface is
lifted. Rust registers a generic trait's other impls as templates and checks
their arguments on instantiation. A concrete method requires a named owner.
An empty block declares no callable, so it needs no owner lookup. -/
def implementationIssue (items : List Item) (effects : List TraitItem) : Option String :=
  let lifted := effects.map fun t => [t.name.text]
  let retained := items.filterMap fun
    | .trait t => if t.keyword == .effect && !t.typeParams.isEmpty then some [t.name.text] else none
    | _ => none
  let owners := items.filterMap fun
    | .struct s => some s.name.text
    | .type t => if t.typeParams.isEmpty then some t.name.text else none
    | _ => none
  items.findSome? fun
    | .impl i =>
      let owner := if concreteImpl i && !i.items.isEmpty && i.ty.text ∉ (builtinImplHeads ++ owners) then
          some ("unknown impl owner " ++ i.ty.text)
        else none
      match i.traitPath with
      | none => owner
      | some p =>
        let path := p.segments.map (·.text)
        if i.traitArgs.isEmpty && path ∈ lifted then owner
        else if path ∈ retained then none
        else if i.traitArgs.isEmpty then some ("unknown impl trait " ++ String.intercalate "::" path)
        else some ("unexpected impl trait arguments for " ++ String.intercalate "::" path)
    | _ => none

/-- All inherent, monomorphic impl blocks of one owner, in declaration order. -/
def inherentMethods (items : List Item) (owner : String) : List FnItem :=
  (bodyInventory items).filterMap fun
    | ⟨.method i, f⟩ =>
      if i.ty.text == owner && i.traitPath.isNone && concreteImpl i then some f else none
    | _ => none

/-- The discipline over every method and function: no parameter type names one of `bad` (the
state, the handler structs, the interfaces); an action is checked by `blockHandles`, with
`I::new()` allowed only outside the step; a function must be pure. -/
def methodsHandles (bound : List String) (plainI keyedI : List (String × String))
    (operations : List (String × TraitMethod)) (bad : List String) (methods derived functions : List FnItem)
    (next : String) (blocking : List (String × String)) : Option String :=
  let c : HCtx := ⟨bound, plainI, keyedI, methods ++ derived, operations, bad, blocking⟩
  let step := stepReach methods next
  (methods ++ functions).findSome? fun f =>
    let c := c.forBody f
    let params := f.params.map fun | .mk n _ _ => n.text
    if !(f.params.all fun | .mk _ t _ => typeOk bad 64 t) then some "instance or state as a parameter"
    else if f.kind == .action then blockHandles c params (f.name.text ∉ step) f.body
    else if pureE c {} (.mk (.block f.body) f.span) then none
    else some "instance in a function"

/-! ### Types reached from model entries

Rust's effects/reach.rs follows names, including a method's bare name, across *all*
models in a file. A collision reaches both declarations. Keep that overapproximation
here, including local type annotations in nested blocks and binder domains so hidden
aliases cannot launder an opaque type. The empty string is not an identifier and
marks an exhausted traversal, which must refuse. -/

namespace EffectTypes

def components : TypeExprKind → List TypeExpr
  | .path _ ts | .anyTrait _ ts | .tuple ts => ts
  | .fnType ps r => r :: ps
  | .range .. => []

def localTypes : ExprKind → List TypeExpr
  | k =>
    let domains := fun (bs : List Binder) => bs.filterMap fun
      | .mk _ (.type t) _ => some t
      | _ => none
    let lets : Block → List TypeExpr := fun | .mk ss _ _ => ss.filterMap fun
      | .let_ _ t _ _ => t
      | _ => none
    match k with
    | .setOf _ bs _ | .seqOf _ bs _ | .mapOf _ _ bs | .any bs (.arms _) => domains bs
    | .quant _ bs b | .any bs (.block b) => domains bs ++ lets b
    | .block b | .if_ _ b _ | .within _ b | .random _ _ b => lets b
    | .closure ps _ => ps.map fun | .mk _ t _ => t
    | .lambda _ ps r _ => r.toList ++ ps.filterMap fun | .mk _ t _ => t
    | _ => []

/-- Written type arguments can themselves contain range expressions. -/
def exprTypes : ExprKind → List TypeExpr
  | .struct _ ts .. | .genericPath _ ts _ => ts
  | k => localTypes k

mutual
  def exprNames : Nat → Expr → List String
    | 0, _ => [""]
    | n + 1, .mk k _ =>
      let here := match k with
        | .path p | .struct p .. | .genericPath p .. => p.segments.map (·.text)
        | .method _ m _ => [m.text]
        | _ => []
      here ++ (exprTypes k).flatMap (typeNames n) ++ (children k).flatMap (exprNames n)
  def typeNames : Nat → TypeExpr → List String
    | 0, _ => [""]
    | n + 1, .mk k _ =>
      let here := match k with
        | .path p _ | .anyTrait p _ => p.segments.map (·.text)
        | .range a b _ => exprNames n a ++ exprNames n b
        | _ => []
      here ++ (components k).flatMap (typeNames n)
end

def entryNames : ModelEntry → List String
  | .atoms t .. => [t.text]
  | .set _ e _ | .const _ e _ => exprNames 256 e
  | .spec s _ => s.segments.map (·.text)
  | .refines rs _ => rs.flatMap fun r => (r.spec.segments ++ r.map.segments).map (·.text)
  | .type t args target _ => t.segments.map (·.text) ++ (target :: args).flatMap (typeNames 64)

def params (f : FnItem) := f.params.map fun | .mk _ t _ => t

def fnNames (f : FnItem) : List String :=
  (f.ret :: params f).flatMap (typeNames 64) ++ exprNames 256 (.mk (.block f.body) f.span)

def payloads : TypeDef → List TypeExpr
  | .atoms => []
  | .alias a => [a]
  | .variant cs => cs.flatMap fun c => match c.payload with
    | .none => []
    | .positional ts => ts
    | .named fs => fs.map (·.ty)

/-- A retained trait needs instance resolution even in an unused field.
The frame only binds lifted interfaces, so refuse storage requiring the
generic resolver. Check alias targets and variant payloads as well. -/
def storageTypes (items : List Item) : List TypeExpr :=
  items.flatMap fun
    | .struct s => s.fields.map (·.ty)
    | .type t => payloads t.def_
    | _ => []

def storageOk (lifted retained : List String) : Nat → TypeExpr → Bool
  | 0, _ => false
  | n + 1, .mk k _ =>
    match k with
    | .anyTrait ⟨[x], _⟩ [] => x.text ∈ lifted
    | .anyTrait .. => false
    | .path ⟨[x], _⟩ ts =>
      (x.text ∉ retained || (ts.isEmpty && x.text ∈ lifted)) && ts.all (storageOk lifted retained n)
    | _ => (components k).all (storageOk lifted retained n)

def supportedStorage (items : List Item) : Bool :=
  let lifted := (localInterfaces items).map (·.name.text)
  let retained := items.filterMap fun
    | .trait t => if t.typeParams.isEmpty then none else some t.name.text
    | _ => none
  (storageTypes items).all (storageOk lifted retained 64)

def edges : Item → List (String × List String)
  | .struct s => [(s.name.text, s.fields.flatMap (typeNames 64 ·.ty) ++ s.derived.flatMap fnNames)]
  | .type t => [(t.name.text, (payloads t.def_).flatMap (typeNames 64))]
  | .const c => [(c.name.text, typeNames 64 c.ty ++ c.value.toList.flatMap (exprNames 256))]
  | .fn f => [(f.name.text, fnNames f)]
  | .impl i => i.items.map fun f => (f.name.text, i.ty.text :: fnNames f)
  | _ => []

/-- Each nonterminal round removes at least one item from the pending edges. -/
def follow : Nat → List (String × List String) → List String → List String
  | 0, _, seen => seen
  | n + 1, todo, seen =>
    let (now, later) := todo.partition fun (k, _) => k ∈ seen
    if now.isEmpty then seen else follow n later (now.flatMap Prod.snd ++ seen)

def reached (items : List Item) : List String :=
  let roots := items.flatMap fun
    | .model m => m.entries.flatMap entryNames
    | .spec s => s.entries.flatMap entryNames
    | _ => []
  let deps := items.flatMap edges
  follow deps.length deps roots

/-- The lifted source can spell a local interface `any I` or `I`. A qualified name
belongs to another module. -/
def namesOne (names : List String) : TypeExpr → Option String
  | .mk (.path ⟨[i], _⟩ []) _ | .mk (.anyTrait ⟨[i], _⟩ []) _ =>
    if i.text ∈ names then some i.text else none
  | _ => none

def containsName (names : List String) : Nat → TypeExpr → Bool
  | 0, _ => true
  | n + 1, .mk k _ =>
    let here := match k with
      | .path ⟨[x], _⟩ _ | .anyTrait ⟨[x], _⟩ _ => x.text ∈ names
      | _ => false
    here || (components k).any (containsName names n)

/-- The only two places an interface may occur in storage. -/
def fieldIface (names : List String) : TypeExpr → Option String
  | .mk (.path ⟨[m], _⟩ [k, v]) _ =>
    if m.text == "Map" && !containsName names 64 k then namesOne names v else none
  | t => namesOne names t

structure Roles where
  ifaces : List String
  /-- Only a binding grants private access to a representation. -/
  handlers : List String
  protectedTypes : List String
  specReads : List String

def roles (names : List String) (items : List Item) : Roles :=
  let handlers := items.flatMap fun
    | .model m => m.entries.filterMap fun e => do
      let (i, h) ← e.handler?
      if i.text ∈ names then some h.text else none
    | _ => []
  -- Also reserve unselected implementation types, as the typed backstop does.
  let implementations := items.flatMap fun
    | .impl i => match i.traitPath with
      | some ⟨[x], _⟩ => if x.text ∈ names then [i.ty.text] else []
      | _ => []
    | _ => []
  let carriers := items.filterMap fun
    | .struct s => if s.fields.any (fun d => (fieldIface names d.ty).isSome)
        then some s.name.text else none
    | _ => none
  let specReads := items.flatMap fun
    | .trait t => if t.name.text ∈ names then
        t.items.filterMap (fun m => if m.isSpec then some m.name.text else none) else []
    | _ => []
  ⟨names, handlers, handlers ++ carriers ++ implementations, specReads⟩

/-- Follow a type back into its expression roots. Stop on exhaustion, including
when a type nested in a local annotation contains another range. -/
def boundsIssue (visit : Expr → Option String) : Nat → TypeExpr → Option String
  | 0, _ => some "type depth"
  | _ + 1, .mk (.range lo hi _) _ => (visit lo).orElse fun _ => visit hi
  | n + 1, .mk k _ => (components k).findSome? (boundsIssue visit n)

/-- Check argument labels before evaluation erases them. Nested expressions
can capture the enclosing receiver. Type bounds always start without one. -/
def bodyIssue (bad paths specs : List String) : Nat → Bool → Expr → Option String
  | 0, _, _ => some "body depth"
  | n + 1, hasSelf, .mk k _ =>
    let go := bodyIssue bad paths specs n
    let named := fun (args : List Arg) => args.any fun | .mk label _ => label.isSome
    let here := match k with
      | .selfValue => if hasSelf then none else some "self without a receiver"
      | .path ⟨o :: m :: _, _⟩ =>
        if o.text ∈ paths then some "qualified access to an opaque type"
        else if m.text ∈ specs then some "spec read in a handler" else none
      | .method _ m args =>
        if named args then some "named method argument"
        else if m.text ∈ specs then some "spec read in a handler" else none
      | .call _ args => if named args then some "named call argument" else none
      | _ => if (localTypes k).any (containsName bad 64) then some "opaque local type" else none
    here.orElse fun _ =>
      ((exprTypes k).findSome? (boundsIssue (go false) 64)).orElse fun _ =>
        (children k).findSome? (go hasSelf)

/-- An action may yield its own state, including the first component of a pair.
The optional value in the second position is still subject to opacity. -/
def resultEscapes (r : Roles) (owner : Option String) (f : FnItem) : Bool :=
  let bad := r.protectedTypes
  match owner, f.kind with
  | some o, .action =>
    let own := fun t => (namesOne [o, "Self"] t).isSome
    match f.ret with
    | .mk (.tuple [a, b]) _ =>
      if own a then containsName ("Self" :: bad) 64 b else containsName bad 64 f.ret
    | t => !own t && containsName bad 64 t
  | _, _ => containsName bad 64 f.ret

def fnIssue (r : Roles) (owner : Option String) (f : FnItem) : Option String :=
  let privateBody := owner.any (· ∈ r.handlers)
  let bad := r.protectedTypes
  if (f.ret :: params f).any (containsName r.ifaces 64) then some "interface in a signature"
  else if !privateBody && (params f).any (containsName bad 64) then some "opaque parameter"
  else if (!privateBody || f.kind == .action) && resultEscapes r owner f then some "opaque result"
  else
    -- A local collection of interface values holds handlers, even when empty.
    let locals := if privateBody then [] else
      r.ifaces ++ (if owner.any (· ∈ bad) then "Self" :: bad else bad)
    let paths := if privateBody then r.ifaces ++ bad.filter (fun x => owner != some x) else bad
    bodyIssue locals paths (if privateBody then r.specReads else []) 256 f.selfParam.isSome
      (.mk (.block f.body) f.span)

/-- A carrier's derived fields are read like stored fields. Rust checks these
even if there is no explicit read in an action (effects/mod.rs, check_file). -/
def derivedIssue (r : Roles) (items : List Item) (s : StructItem) : Option String :=
  if s.derived.isEmpty then none else
  let plain := plainIfaces r.ifaces s
  let keyed := keyedIfaces r.ifaces s
  if let some w := s.derived.findSome? (fnIssue r (some s.name.text)) then some w
  else if plain.isEmpty && keyed.isEmpty then none
  else
    -- Even a carrier outside the selected state can call a helper from a derived field.
    let methods := inherentMethods items s.name.text
    let c : HCtx := ⟨r.ifaces, plain, keyed, methods ++ s.derived, [],
      "Self" :: (r.ifaces ++ r.protectedTypes), []⟩
    let impure := fun (f : FnItem) => !pureE (c.forBody f) {} (.mk (.block f.body) f.span)
    let deps := methods.map fun f => (f.name.text, selfCalls f)
    let called := follow deps.length deps (s.derived.flatMap selfCalls)
    if s.derived.any impure then some "instance in a derived field"
    else if methods.any (fun f => f.name.text ∈ called && impure f)
      then some "instance in a function"
    else none

/-- Run positional-argument checks even in a unit with no effects, and even in
unreached functions. Only the representation checks depend on type reachability. -/
def itemIssue (r : Roles) (items : List Item) (seen : List String) (item : Item) : Option String :=
  let active := fun (key : String) => !r.ifaces.isEmpty && key ∈ seen
  let bound := boundsIssue (bodyIssue (r.ifaces ++ r.protectedTypes) r.protectedTypes [] 256 false) 64
  let fnBounds := fun (f : FnItem) => (f.ret :: params f).findSome? bound
  let callable := fun (owner : Option String) (f : FnItem) =>
    (fnBounds f).orElse fun _ =>
      if active f.name.text then fnIssue r owner f
      else bodyIssue [] [] [] 256 f.selfParam.isSome (.mk (.block f.body) f.span)
  let bad := containsName r.protectedTypes 64
  match item with
  | .struct s =>
    let malformed := if !active s.name.text then none
      else if s.fields.any (fun d => (fieldIface r.ifaces d.ty).isNone && containsName r.ifaces 64 d.ty)
        then some "interface nested in a field"
      else if s.name.text ∉ r.handlers &&
        s.fields.any (fun d => (fieldIface r.ifaces d.ty).isNone && bad d.ty)
        then some "opaque field"
      else if s.derived.any (bad ·.ret) then some "opaque derived field" else none
    malformed.orElse fun _ =>
      (s.fields.findSome? (bound ·.ty)).orElse fun _ =>
        (s.derived.findSome? fnBounds).orElse fun _ => derivedIssue r items s
  | .type t =>
    let ts := payloads t.def_
    if active t.name.text && ts.any (containsName (r.ifaces ++ r.protectedTypes) 64)
    then some "opaque alias or payload" else ts.findSome? bound
  | .const c =>
    if active c.name.text && containsName r.ifaces 64 c.ty then some "interface in a constant"
    else if active c.name.text && bad c.ty then some "opaque constant" else bound c.ty
  | .impl i =>
    ((i.tyArgs ++ i.traitArgs).findSome? bound).orElse fun _ =>
      i.items.findSome? (callable (some i.ty.text))
  | .fn f => callable none f
  | .trait t => t.items.findSome? fun m =>
      (m.ret :: m.params.map fun | .mk _ ty _ => ty).findSome? bound
  | _ => none

/-- Only the selected model supplies constant expressions. Its other settings
are restricted to names, lists of names and a Boolean by the frame reader. -/
def check (items : List Item) (names : List String) (bindings : List Expr) : Option String :=
  let r := roles names items
  let seen := if names.isEmpty then [] else reached items
  if "" ∈ seen then some "type reachability depth" else
  (items.findSome? (itemIssue r items seen)).orElse fun _ =>
    let opaqueNames := r.ifaces ++ r.protectedTypes
    bindings.findSome? (bodyIssue opaqueNames opaqueNames [] 256 false)

end EffectTypes

/-! ### Commitment

Only a direct operation can establish commitment in this fragment. State-action
binds are refused, and a tail call leaves no continuation. Rust checks for a
potential stop in the lowered action graph. Here the graph comes from source,
including private methods. Calls on self and qualified calls retain the owner.
For another receiver any action with the same name is a possible target. -/

namespace Commitment

def literal : Expr → Bool
  | .mk (.set (_ :: _)) _ => true
  | _ => false

def blocks : Block → Bool
  | .mk ss _ _ => ss.any fun
    | .let_ p .. => !irrefutable p
    | .require .. | .requireLet .. => true

def choice : Binder → Bool
  | .mk _ (.in_ e) _ => !literal e
  | .mk _ (.type _) _ => false

/-- A possible stop, including the else arm of a guard. A choice from a set
written out with at least one element always has a successor. -/
def direct : ExprKind → Bool
  | .block b | .within _ b | .quant _ _ b => blocks b
  | .if_ _ b e => blocks b || e.isNone
  | .any bs (.block b) => bs.any choice || blocks b
  | .any bs (.arms arms) => bs.any choice || arms.isEmpty
  | .random _ e b => !literal e || blocks b
  | .call (.mk (.path ⟨[x], _⟩) _) args =>
    x.text == "one_of" && !(match args with | [.mk _ e] => literal e | _ => false)
  | .try_ _ => true
  | _ => false

/-- The reserved empty name denotes a direct stop or an exhausted traversal.
A bare method name covers every owner when the receiver is unresolved. -/
def calls (owner : String) : Nat → Expr → List String
  | 0, _ => [""]
  | n + 1, .mk k _ =>
    if direct k then [""] else
    let here := match k with
      | .method (.mk .selfValue _) m _ => [owner ++ "::" ++ m.text]
      | .method _ m _ => [m.text]
      | .call (.mk (.path ⟨[o, m], _⟩) _) _ =>
        [(if o.text == "Self" then owner else o.text) ++ "::" ++ m.text]
      | .call (.mk (.path ⟨[f], _⟩) _) _ => [f.text]
      | _ => []
    here ++ (children k).flatMap (calls owner n)

/-- Reverse edges propagate the possibility of stopping to all callers.
The fixed point also handles cycles and does not depend on declaration order. -/
def incoming (owner : String) (f : FnItem) : List (String × List String) :=
  if f.kind != .action then [] else
  let key := if owner.isEmpty then f.name.text else owner ++ "::" ++ f.name.text
  let deps := calls owner 256 (.mk (.block f.body) f.span)
  (key, [f.name.text]) :: deps.map (·, [key])

def blocking (items : List Item) (bound : List (String × EffectBinding)) : List (String × String) :=
  let deps := (bodyInventory items).flatMap fun b => incoming (b.site.owner.getD "") b.fn
  let stops := EffectTypes.follow deps.length deps [""]
  bound.flatMap fun (i, b) => b.iface.items.filterMap fun t =>
    if b.struct.name.text ++ "::" ++ t.name.text ∈ stops then some (i, t.name.text) else none

end Commitment

/-- The single entry unit's state, spelled directly, as `Self` on its
impl, or through local aliases. A simple chain visits at most every alias. -/
def returnsState (state : String) (aliases : List (String × TypeExpr)) (ret : TypeExpr) : Bool :=
  match ret with
  | .mk (.path ⟨[x], _⟩ []) _ => x.text == "Self" || resolves aliases.length x.text
  | _ => false
where
  resolves (fuel : Nat) (name : String) : Bool :=
    if fixedWidthName name then false
    else if name == state then true
    else match fuel with
      | 0 => false
      | n + 1 =>
        match Ident.lookup name aliases with
        | some (.mk (.path ⟨[x], _⟩ []) _) => resolves n x.text
        | _ => false

/-- Rust's `behavior` checks the selected actions' signatures. The pilot
runs init with no locals and supplies the state only as next's receiver. -/
def behaviorIssue (state : String) (aliases : List (String × TypeExpr))
    (init next : FnItem) : Option String :=
  if init.kind != .action then some "init is an action"
  else if init.selfParam.isSome || !init.params.isEmpty then some "init takes parameters"
  else if !returnsState state aliases init.ret then some "init must return the state"
  else if next.kind != .action then some "next is an action"
  else if next.selfParam.isNone || !next.params.isEmpty then some "next must take only self"
  else if !returnsState state aliases next.ret then some "next must return the state"
  else none

private def readFrameBody (g : Graph) (m : String) : Res Frame := do
  let (unit, items) ← entryItems g
  match items.findSome? defaultFeatureIssue with
  | some w => .gap (.frame ("handle discipline: " ++ w))
  | none => pure ()
  itemsRead items
  match items.findSome? reservedType with
  | some name => .gap (.frame ("handle discipline: reserved type " ++ name))
  | none => pure ()
  let model ← selectModel m items
  let es := model.entries
  entriesRead es
  let positioned := indexed 0 es
  let domains := es.filterMap fun
    | .atoms t xs _ => some (t.text, xs.map (·.text)) | _ => none
  let variants := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs.map (·.name.text)) | _ => none
  let ctors := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs) | _ => none
  let aliases := items.filterMap fun
    | .type ⟨n, [], .alias t, _⟩ => some (n.text, t) | _ => none
  let bindings := positioned.filterMap fun
    | (i, .const n v _) => some (n.text, i, v) | _ => none
  let consts ← mapM' (fun (c : ConstItem) =>
      match c.value, bindings.find? (·.1 = c.name.text), isNat c.ty with
      | _, _, true => .gap (.construct "Nat constant" c.span)
      | none, some (_, i, v), false => .ok (c.name.text, i, v)
      | some _, _, false => .gap (.construct "constant value on the declaration" c.span)
      | none, none, false => .gap (.name c.name.text))
    (items.filterMap fun | .const c => some c | _ => none)
  let (initE, _) ← opt "init" (setting es "init")
  let (nextE, _) ← opt "next" (setting es "next")
  let (io, im) ← opt "init path" (pair initE)
  let (no, nm) ← opt "next path" (pair nextE)
  if io.text ≠ no.text then .gap (.frame "init and next owners") else
  let state ← opt "state struct" (items.findSome? fun
    | .struct s => if s.name.text = io.text ∧ s.typeParams = [] then some s else none
    | _ => none)
  let methods := inherentMethods items io.text
  let inventory := bodyInventory items
  let functions := inventory.filterMap fun | ⟨.free, f⟩ => some f | _ => none
  let structs : List StructItem := items.filterMap fun | .struct s => some s | _ => none
  -- Implementations and derived fields use their owner, free functions and bindings the state.
  let bodies : List (StructItem × Expr) := inventory.map fun b =>
    let own : StructItem := match b.site with
      | .derived s => s
      | .method i => (structs.find? fun (s : StructItem) => s.name.text == i.ty.text).getD state
      | .free => state
    (own, Expr.mk (.block b.fn.body) b.fn.span)
  match (bodies ++ bindings.map (state, ·.2.2)).findSome? (fun (st, e) => recordGap st 256 e) with
  | some g => .gap g
  | none => pure ()
  let effects ← checkedInterfaces items
  match implementationIssue items effects with
  | some w => .gap (.frame ("handle discipline: " ++ w))
  | none => pure ()
  let bound ← mapM' (fun (i, h) => do
      let iface ← opt ("handle discipline: no effect interface " ++ i.text)
        (effects.find? (·.name.text == i.text))
      let st ← opt ("handle discipline: a handler that is not a struct: " ++ h.text) (structs.find? fun s => s.name.text = h.text ∧ s.typeParams = [])
      let ops ← opt ("handle discipline: no implementation of " ++ i.text) (items.findSome? fun
        | .impl im =>
          if im.ty.text = h.text ∧ concreteImpl im ∧ im.traitPath.map (·.segments.map (·.text)) = some [i.text]
          then some im.items else none
        | _ => none)
      pure (i.text, (⟨iface, st, ops⟩ : EffectBinding)))
    (es.filterMap ModelEntry.handler?)
  let names := bound.map (·.1)
  let handlers := bound.map (·.2.struct.name.text)
  let plainType := typeOk (names ++ handlers) 64
  let fieldOk := fun (d : FieldDecl) => (ifaceOf names d.ty).isSome || plainType d.ty ||
    match d.ty with
    | .mk (.path ⟨[m], _⟩ [k, v]) _ => m.text = "Map" && (ifaceOf names v).isSome && plainType k
    | _ => false
  -- Declaration checks precede the short circuit for a model with no instances.
  match if let some w := effects.findSome? declCheck then some w
      else if let some w := duplicateCallable [] (callableKeys items) then some w
      else if let some w := duplicateDeclaration items es then some w
      else if names = [] then none
      -- A fixed-width spelling in the substituted storage type denotes a scalar.
      else if bound.any (fun (i, b) => fixedWidthName b.struct.name.text &&
        state.fields.any (fun d => EffectTypes.fieldIface names d.ty == some i)) then
        some "fixed-width name for a stored handler"
      else if let some w := bound.findSome? (fun (_, b) => conformance b.struct.name.text b.iface b.ops) then
        some w
      else if !(state.fields.all fieldOk) ∨
          !(bound.all fun b => b.2.struct.fields.all (plainType ·.ty)) then
        some "instance in an unsupported field"
      else methodsHandles names (plainIfaces names state) (keyedIfaces names state)
        (bound.flatMap fun (i, b) => b.iface.items.map (i, ·))
        ("Self" :: state.name.text :: names ++ bound.map (·.2.struct.name.text)) methods state.derived functions
        nm.text (Commitment.blocking items bound) with
  | some w => .gap (.frame ("handle discipline: " ++ w))
  | none => pure ()
  match EffectTypes.check items (effects.map (·.name.text)) (bindings.map (·.2.2)) with
  | some w => .gap (.frame ("handle discipline: " ++ w))
  | none => pure ()
  match (methods ++ functions).find? (fun f => isNat f.ret ∨ f.params.any fun | .mk _ t _ => isNat t) with
  | some f => .gap (.construct "Nat parameter or result" f.span)
  | none => pure ()
  let method := fun (n : String) =>
    opt ("handle discipline: no state method " ++ n) (methods.find? (·.name.text = n))
  let init ← method im.text
  let next ← method nm.text
  match behaviorIssue state.name.text aliases init next with
  | some w => .gap (.frame ("handle discipline: " ++ w))
  | none => pure ()
  let assumptions ← match settingAt es "assumptions" with
    | none => pure []
    | some (j, v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let f ← opt "assumption name" (bare e)
          let fn ← opt ("function " ++ f.text) (functions.find? (·.name.text = f.text))
          pure (⟨.assumptions, j, i, e⟩, fn))
        (indexed 0 xs)
  let requests ← match settingAt es "invariants" with
    | none => pure []
    | some (j, v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let (o, mem) ← opt "invariant path" (pair e)
          if o.text ≠ io.text then .gap (.frame "invariant owner") else
          let fn ← method mem.text
          pure (⟨.invariants, j, i, e⟩, fn))
        (indexed 0 xs)
  let deadlock ← match settingAt es "deadlock" with
    | none => pure .absent
    | some (j, .mk (.bool b) vs, _) => pure (.explicit j b vs)
    | some (_, e, _) => .gap (.construct "deadlock" (exprSpan e))
  let constTys := items.filterMap fun | .const c => some (c.name.text, c.ty) | _ => none
  pure { unit, domains, variants, ctors, aliases, consts, constTys, state, methods, functions, init, next,
         assumptions, requests, deadlock, bound }

/-- Every stored interface in the file needs a handler in the selected model.
Unlike type reachability, this includes fields of unused structs. -/
def storedInterfaces (g : Graph) : List String :=
  g.files.flatMap fun file =>
    let names := (localInterfaces file.ast.items).map (·.name.text)
    if names.isEmpty then [] else file.ast.items.flatMap fun
      | .struct s => s.fields.filterMap (EffectTypes.fieldIface names ·.ty)
      | _ => []

def hasEffects (items : List Item) : Bool :=
  items.any fun | .trait t => t.keyword == .effect | _ => false

def admissionTypes (items : List Item) (fr : Frame) : ActionTypes.Types :=
  let ordinary := !hasEffects items
  -- Rust's suite tries proof for an abstract model with obligations.
  -- In the frame grammar those are invariant requests. Abstract atoms
  -- are finite in Program.finite, but this supplies no evaluation values.
  let abstractAtoms := ordinary && !fr.requests.isEmpty
  -- Record every declared arity, even when there is no domain fact.
  -- An ordinary generic with closed storage needs no type substitution.
  -- Refuse to derive such a fact if a parameter may occur or the scan ends
  -- early. Use the same nominal fixed point as for non-generic storage.
  let arities := items.filterMap fun
    | .struct s => some (s.name.text, s.typeParams.length)
    | .type t => some (t.name.text, t.typeParams.length)
    | _ => none
  let closed := fun (params : List Ident) (fields : List TypeExpr) =>
    params.isEmpty || (ordinary && fields.all fun t =>
      let names := EffectTypes.typeNames 64 t
      "" ∉ names && params.all (·.text ∉ names))
  let extraAliases := items.filterMap fun
    | .type ⟨x, ps@(_ :: _), .alias t, _⟩ =>
      if closed ps [t] then some (x.text, t) else none
    | _ => none
  let definitions := items.filterMap fun
    | .struct s =>
      let fields := s.fields.map (·.ty)
      if closed s.typeParams fields then some (s.name.text, fields) else none
    | .type ⟨x, [], .atoms, _⟩ =>
      if abstractAtoms || (fr.domains.lookup x.text).isSome then some (x.text, []) else none
    | .type ⟨x, ps, d@(.variant _), _⟩ =>
      let fields := EffectTypes.payloads d
      if closed ps fields then some (x.text, fields) else none
    | _ => none
  ActionTypes.typesFor (fr.aliases ++ extraAliases) fr.constTys definitions ordinary arities

/-- The only impls omitted by the concrete pass are templates. As in
`fn_items` and `monoImpl`, an inherent impl on an alias or built-in waits
for a receiver type. No such specialization is performed by this fragment. -/
def concreteMethod (items : List Item) (i : ImplItem) : Bool :=
  concreteImpl i &&
  !(items.any fun
    | .struct s => s.name.text == i.ty.text && !s.typeParams.isEmpty
    | .type t => i.traitPath.isNone && i.ty.text == t.name.text &&
        match t.def_ with | .alias _ => true | _ => false
    | _ => false) &&
  match i.traitPath with
  | none => i.ty.text ∉ builtinImplHeads
  | some ⟨[x], _⟩ => (localInterfaces items).any (·.name.text == x.text)
  | _ => false

def BodySite.concrete (items : List Item) : BodySite → Bool
  | .free => true
  | .derived _ => true
  | .method i => concreteMethod items i

def concreteBodies (items : List Item) :=
  (bodyInventory items).filter fun b => b.site.concrete items

/-- Preserve the declaring parameters until every reachable template
has passed the bound check. No substitution is performed here. -/
structure DeclarationRoots where
  concrete : List TypeExpr
  templates : List Item

def DeclarationRoots.types (d : DeclarationRoots) :=
  d.concrete ++ EffectTypes.storageTypes d.templates

/-- Only occurrences inside endpoints can make a range depend on a
template argument. A parameter in a sibling field or a tuple component
does not suffice. Name overlap is conservative, including value paths. -/
def templateBoundIssue (item : Item) : Option String :=
  let params := match item with
    | .struct s => s.typeParams
    | .type t => t.typeParams
    | _ => []
  let endpoint := fun e =>
    let names := EffectTypes.exprNames 64 e
    if "" ∈ names then some "template reference depth exhausted"
    else if params.any (·.text ∈ names) then some "parameter in a template bound"
    else none
  let bound := EffectTypes.boundsIssue endpoint 64
  ((EffectTypes.storageTypes [item]).findSome? bound).orElse fun _ =>
    match item with
    | .struct s => s.derived.findSome? fun f =>
        ((f.ret :: EffectTypes.params f).findSome? bound).orElse fun _ =>
          annotations bound 256 (.mk (.block f.body) f.span)
    | _ => none
where
  annotations (bound : TypeExpr → Option String) : Nat → Expr → Option String
    | 0, _ => some "template reference depth exhausted"
    | n + 1, .mk k _ =>
      ((EffectTypes.exprTypes k).findSome? bound).orElse fun _ =>
        (children k).findSome? (annotations bound n)

/-- Type roots outside concrete callables. Rust elaborates ordinary storage
and constants even when unused. Only selected effects supply operation
signatures. Impl arguments belong to deferred blocks, and model handler
bindings are bare names. Follow references to generic storage using the
existing conservative name traversal, without instantiating templates. -/
def declarationTypes (items : List Item) (fr : Frame) (bodies : List CallableBody) :
    Option DeclarationRoots :=
  let (templates, concrete) := items.partition fun
    | .struct s => !s.typeParams.isEmpty
    | .type t => !t.typeParams.isEmpty
    | _ => false
  let operations := fr.bound.flatMap fun (_, b) => b.iface.items.flatMap fun m =>
    m.ret :: m.params.map fun | .mk _ t _ => t
  let roots := EffectTypes.storageTypes concrete ++ fr.constTys.map Prod.snd ++ operations
  if templates.isEmpty then some ⟨roots, []⟩ else
  let uses := roots.flatMap (EffectTypes.typeNames 64) ++
    bodies.flatMap (EffectTypes.fnNames ·.fn) ++
    fr.consts.flatMap fun (_, _, e) => EffectTypes.exprNames 256 e
  let deps := templates.flatMap EffectTypes.edges
  let seen := EffectTypes.follow deps.length deps uses
  -- The empty name signals exhaustion in either a root or a followed
  -- declaration. Never filter templates against an incomplete list.
  if "" ∈ seen then none else
  let referenced := templates.filter fun
    | .struct s => s.name.text ∈ seen
    | .type t => t.name.text ∈ seen
    | _ => false
  some ⟨roots, referenced⟩

/-- Every concrete body gets the same checks, independently of model
reachability. Only the owner, receiver and visible methods vary by site. -/
structure BodyChecks where
  types : ActionTypes.Types
  state : StructItem
  consts : List (String × TypeExpr)
  effects : List TraitItem
  structs : List StructItem
  bodies : List CallableBody
  declarations : Option DeclarationRoots

def admission (items : List Item) (fr : Frame) : BodyChecks :=
  let bodies := concreteBodies items
  ⟨admissionTypes items fr, fr.state, fr.constTys, localInterfaces items,
   items.filterMap (fun | .struct s => some s | _ => none), bodies,
   declarationTypes items fr bodies⟩

def BodyChecks.context (a : BodyChecks) (owner : Option String) (receiver : Bool) :
    ActionTypes.Context :=
  let who : ActionTypes.Owner := match owner with
    | none => .free
    | some o => match a.structs.find? (·.name.text == o) with
      | some s => .record s
      | none => .nominal o
  let members := fun o => a.bodies.filterMap fun b =>
    if b.site.owner == o then some b.fn else none
  ⟨who, receiver, a.state, a.types, a.consts, if owner.isSome then members owner else [],
   members none, a.effects⟩

def BodyChecks.forBody (a : BodyChecks) (b : CallableBody) :=
  a.context b.site.owner b.fn.selfParam.isSome

def BodyChecks.bodyIssue (a : BodyChecks) (b : CallableBody) : Option String :=
  if ActionTypes.accepts (a.forBody b) b.fn then none else
    let prefixName := (b.site.owner.map (· ++ "::")).getD ""
    some ("unsupported action types in " ++ prefixName ++ b.fn.name.text)

/-- Constants are expression roots without a callable signature. Model
predicates must fit the arguments supplied by the evaluator. -/
def BodyChecks.modelIssue (a : BodyChecks) (fr : Frame) : Option String :=
  let free := a.context none false
  -- Atom labels are in scope at model entries, after constant lookup.
  let labels : ActionTypes.Env := fr.domains.flatMap fun (name, xs) =>
    xs.filterMap fun x =>
      if (a.consts.lookup x).isSome then none else some (x, some (.named name))
  let constant := fun (name, _, value) =>
    let ok := (a.consts.lookup name >>= free.ty).any fun t =>
      ActionTypes.fits (ActionTypes.infer free 256 .value labels) t value
    if ok then none else some ("unsupported constant type in " ++ name)
  let invalid := fun (receiver : Bool) (f : FnItem) =>
    f.kind != .fn || f.selfParam.isSome != receiver || !f.params.isEmpty ||
      a.types.ty (if receiver then some (.named fr.state.name.text) else none) f.ret != some .boolean
  if let some w := fr.consts.findSome? constant then some w
  else if fr.assumptions.any (invalid false ·.2) then some "assumption signature"
  else if fr.requests.any (invalid true ·.2) then some "invariant signature"
  else none

/-- Resolve the declarations that supply domain facts even when unused.
Generic derived fields are outside the concrete owner grammar. -/
def BodyChecks.declarationIssue (a : BodyChecks) : Item → Option String
  | .struct s =>
    if !s.typeParams.isEmpty then
      if s.derived.isEmpty then none else some "derived field on a generic owner"
    else if s.fields.any (fun f => (a.types.ty none f.ty).isNone) then
      some ("unsupported field type in " ++ s.name.text)
    else none
  | .type ⟨n, [], .atoms, _⟩ =>
    if (a.types.nominal.lookup n.text).isSome then none else some ("missing atom domain " ++ n.text)
  | .type ⟨n, [], d, _⟩ =>
    if (EffectTypes.payloads d).all (fun t => (a.types.ty none t).isSome) then none
    else some ("unsupported type declaration " ++ n.text)
  | _ => none

/-! ## Binder admission (F0012, F0014)

Walk original source bodies, including unreachable expressions. This pass
has no action, result, or placement rules. Only expressions that supply a
domain need type information. An ordinary expression outside the small
inference fragment still gets traversed for binders and tuple dependencies.
-/
namespace BinderAdmission
open ActionTypes

/-- Names hidden from later domains of this list. Track lexical shadowing
separately from missing type information. A nested binder list starts with
the surrounding scope, not with a fresh list of visible names. -/
structure Scope where
  env : Env := []
  hidden : List String := []

def Scope.push (s : Scope) (x : String) (t : Option Ty) : Scope :=
  ⟨(x, t) :: s.env, s.hidden.filter (· != x)⟩

mutual
  /-- Only for lexical shadowing. Matches and ordinary lets have a
  larger pattern grammar than binders. -/
  def names : Pattern → List String
    | .mk (.path ⟨[x], _⟩) _ => [x.text]
    | .mk (.tuple ps) _ | .mk (.positional _ ps) _ | .mk (.or ps) _ => parts ps
    | .mk (.named _ fs _) _ => fields fs
    | _ => []
  def parts : List Pattern → List String
    | [] => []
    | p :: ps => names p ++ parts ps
  def fields : List (Ident × Option Pattern) → List String
    | [] => []
    | (_, some p) :: fs => names p ++ fields fs
    | (x, none) :: fs => x.text :: fields fs
end

def Scope.shadow (s : Scope) (p : Pattern) : Scope :=
  (names p).foldl (fun acc x => acc.push x none) s

def Scope.extend (s : Scope) (entries : Env) : Scope :=
  ⟨entries ++ s.env, s.hidden.filter fun x => !(entries.any (·.1 == x))⟩

/-- Reuse the known expression type when available. A sequence can
supply a sum or sequence comprehension, never an ordinary quantifier.
Failure to infer a general expression supplies no type fact. -/
def element (c : Context) (s : Scope) (seq : Bool) (e : Expr) : Option (Option Ty) :=
  match e with
  | .mk (.range ..) _ => some (some .integer)
  | _ => match infer c 256 .value s.env e with
    | some (.set t) => some (some t)
    | some (.seq t) => if seq then some (some t) else none
    | some _ => none
    | none => match e with
      | .mk (.seq _) _ | .mk (.seqOf ..) _ => if seq then some none else none
      | .mk (.map _) _ | .mk (.mapOf ..) _ | .mk (.tuple _) _ => none
      | _ => some none

abbrev Visit := Scope → Expr → Bool

/-- A binder is visible in the body. In the following domains only a
whole name is visible, unless a later binding introduces it anew. -/
def group (c : Context) (visit : Visit) (s : Scope) (seq : Bool) (bs : List Binder) :
    Option Scope := do
  let mut body := s
  let mut domains := s
  for .mk p d _ in bs do
    let ty ← match d with
      | .type a => (c.domain a).map some
      | .in_ e => do
        guard (visit domains e)
        element c domains seq e
    let entries ← binderEntries p ty
    body := body.extend entries
    domains := domains.extend entries
    if let .mk (.tuple _) _ := p then
      domains := { domains with hidden := entries.map Prod.fst ++ domains.hidden }
  return body

def block (c : Context) (visit : Visit) (s : Scope) : Block → Bool
  | .mk ss tail _ => Id.run do
    let mut here := s
    for stmt in ss do
      unless (stmtExprs stmt).all (visit here) do return false
      match stmt with
      | .let_ p t v _ =>
        let fact := match t with
          | some a => c.ty a
          | none => infer c 256 .value here.env v
        here := ((bindPattern [] p fact).map here.extend).getD (here.shadow p)
      | .requireLet p _ _ => here := here.shadow p
      | .require .. => pure ()
    return visit here tail

def bounds (visit : Visit) (ts : List TypeExpr) : Bool :=
  ts.all fun t => (EffectTypes.boundsIssue (fun e => if visit {} e then none else some "binder") 64 t).isNone

def check (c : Context) : Nat → Visit
  | 0 => fun _ _ => false
  | n + 1 => fun s (.mk k _) =>
    let visit := check c n
    let go := visit s
    let binders := group c visit s
    let blk := block c visit
    bounds visit (EffectTypes.exprTypes k) &&
    match k with
    | .path ⟨[x], _⟩ => x.text ∉ s.hidden
    | .struct _ _ fields _ =>
      fields.all (fun (x,v) => v.isSome || x.text ∉ s.hidden) && (children k).all go
    | .quant q bs b => (binders (q == .sum) bs).any (blk · b)
    | .any bs a => (binders false bs).any fun inner => match a with
      | .block b => blk inner b
      | .arms xs => xs.all (visit inner)
    | .mapOf key value bs =>
      (binders false bs).any fun inner =>
        mapKey s.env inner.env bs key && visit inner key && visit inner value
    | .setOf v bs f => (binders false bs).any fun inner => visit inner v && f.all (visit inner)
    | .seqOf v bs f => (binders true bs).any fun inner => visit inner v && f.all (visit inner)
    | .block b | .within _ b => blk s b
    | .if_ e b alt => go e && blk s b && alt.all go
    | .random x e b => go e && blk (s.push x.text none) b
    | .match_ e arms => go e && arms.all fun | .mk p b _ => visit (s.shadow p) b
    | .guardedMatch e arms => go e && arms.all fun
      | (.mk p b _, g) =>
        let inner := s.shadow p
        g.all (visit inner) && visit inner b
    | .closure ps v => visit (ps.foldl (fun acc (.mk x t _) => acc.push x.text (c.ty t)) s) v
    | .lambda _ ps _ v => visit (ps.foldl (fun acc (.mk p _ _) => acc.shadow p) s) v
    | _ => (children k).all go

def accepts (c : Context) (f : FnItem) : Bool :=
  let params := f.params.map fun | .mk x t _ => (x.text, c.ty t)
  bounds (check c 256) (f.ret :: EffectTypes.params f) &&
    check c 256 { env := params } (.mk (.block f.body) f.span)

end BinderAdmission

/-- The common pass depends on source binder sites only. It never asks
for an action result, a placement decision or an effect signature. -/
def BodyChecks.binderIssue (a : BodyChecks) (fr : Frame) : Option String :=
  let body (b : CallableBody) :=
    if BinderAdmission.accepts (a.forBody b) b.fn then none else
      some ("invalid binder in " ++ (b.site.owner.map (· ++ "::")).getD "" ++ b.fn.name.text)
  let root := a.context none false
  (a.bodies.findSome? body).orElse fun _ =>
    match a.declarations with
    | none => some "template reference depth exhausted"
    | some d =>
      (d.templates.findSome? templateBoundIssue).orElse fun _ =>
        if !BinderAdmission.bounds (BinderAdmission.check root 256) d.types then
          some "invalid binder in a declared type"
        else fr.consts.findSome? fun (name, _, e) =>
          if BinderAdmission.check root 256 {} e then none else some ("invalid binder in " ++ name)

/-- Keep the effect pass and its diagnostic order independent of the
binder check. In particular a plain unit never runs action inference on
its results, declarations or model predicates. -/
def BodyChecks.effectIssue (a : BodyChecks) (items : List Item) (fr : Frame) : Option String :=
  if !hasEffects items then none else
  match a.bodies.findSome? a.bodyIssue with
  | some w => some w
  | none => (items.findSome? a.declarationIssue).orElse fun _ => a.modelIssue fr

def actionIssue (items : List Item) (fr : Frame) : Option String :=
  let a := admission items fr
  (a.effectIssue items fr).orElse fun _ => a.binderIssue fr

/-- #604. The experimental reader has no specialization evidence.
Require ground declarations and eagerly checked methods throughout the
source, even in unused blocks. In particular, a built-in or alias can
dispatch an inherent method on demand without any type parameters. -/
def monomorphicItem (items : List Item) : Item → Bool
  | .type t => t.typeParams.isEmpty
  | .struct s => s.typeParams.isEmpty && s.derived.all (·.typeParams.isEmpty)
  | .trait t => t.keyword == .effect && t.typeParams.isEmpty && t.laws.isEmpty
  | .fn f => f.typeParams.isEmpty
  | .impl i =>
    concreteMethod items i && i.bounds.isEmpty && i.items.all (·.typeParams.isEmpty)
  | .const _ | .model _ => true
  | .test _ | .use _ | .spec _ | .interface _ => false

def monomorphicUnit (items : List Item) : Bool :=
  items.all (monomorphicItem items)

def readFrame (g : Graph) (m : String) : Res Frame :=
  match readFrameBody g m with
  | .ok fr =>
    if !(g.files.all fun file => EffectTypes.supportedStorage file.ast.items) then
      .gap (.frame "handle discipline: unsupported stored interface")
    else
    match (storedInterfaces g).find? (fun i => i ∉ fr.bound.map Prod.fst) with
    | some i => .gap (.frame ("handle discipline: no handler for " ++ i))
    | none =>
      match g.files.findSome? (fun file => actionIssue file.ast.items fr) with
      | some w =>
        .gap (.frame (if g.files.any (hasEffects ·.ast.items) then "handle discipline: " ++ w else w))
      | none =>
        -- Keep earlier diagnostics. No candidate can load until the
        -- entire source passes this independent syntactic restriction.
        if g.files.all (monomorphicUnit ·.ast.items) then .ok fr
        else .gap (.frame "handle discipline: outside monomorphic fragment")
  | .gap w => .gap w
  | .fault => .fault

theorem stored_interfaces_bound {g : Graph} {m : String} {fr : Frame}
    (h : readFrame g m = .ok fr) :
    ∀ i ∈ storedInterfaces g, i ∈ fr.bound.map Prod.fst := by
  unfold readFrame at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i missing
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simpa using List.find?_eq_none.mp missing

end SourceSem
