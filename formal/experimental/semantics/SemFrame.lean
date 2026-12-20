import SemValue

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
  /-- Type aliases `type R = T;`, by name. Only range targets are read. -/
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

/-- Every item is one this slice reads. -/
def itemsRead (items : List Item) : Res Unit :=
  match items.find? (fun
      | .const _ | .type _ | .struct _ | .impl _ | .fn _ | .model _ => false
      | .trait t => t.keyword != .effect
      | _ => true) with
  | some _ => .gap (.frame "declaration")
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
one, which must go back where the consumed one came from. This is the source rule the Rust
lowering enforces, for the pilot fragment: an action's body is `let` statements and a tail.

* An operation on `self.F` (a field `any I`) or on `self.F[k]` (a table of `any I`) consumes
  it; an operation on a local instance consumes the local. Nothing is consumed twice.
* The instance an operation returns (a `let x` or the first name of `let (x, r)`) has the
  origin of the one it consumed. `let y = x` moves a local `x` to `y`; a field of `self` is
  never moved by `let`. `I::new()` returns a fresh instance, with no origin.
* The tail record puts each live instance with an origin back at it: `F: x`, or
  `F: self.F.update(k, x)` with the same key `k`. It puts no instance anywhere else, and no
  field `G` of `self` in another instance field.
* A tail that is not a record literal leaves no live instance with an origin.
* Anything else that names a handle field of `self`, an instance with an origin or a
  consumed one, or a construct this check does not look inside (`mentions` gives `?`), is
  refused: an unread shape never passes silently. -/

inductive Origin where
  | field (f : String)
  | key (f k : String)
  | fresh
  deriving DecidableEq

def ifaceOf (bound : List String) : TypeExpr → Option String
  | .mk (.anyTrait ⟨[i], _⟩ []) _ => if i.text ∈ bound then some i.text else none
  | _ => none

def plainHandles (bound : List String) (st : StructItem) : List String :=
  st.fields.filterMap fun d => (ifaceOf bound d.ty).map fun _ => d.name.text

def keyedHandles (bound : List String) (st : StructItem) : List String :=
  st.fields.filterMap fun d => match d.ty with
    | .mk (.path ⟨[m], _⟩ [_, v]) _ =>
      if m.text = "Map" ∧ (ifaceOf bound v).isSome then some d.name.text else none
    | _ => none

def selfField : Expr → Option String
  | .mk (.field (.mk .selfValue _) f) _ => some f.text
  | _ => none

def localName : Expr → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

/-- What an expression names: `self.f` for a field of `self`, `self().m` for a call of a
method on `self`, `self` for `self` as a value, `x` for a local, and `?` for a construct this
check does not look inside. `self` as the receiver of a field or method, or as a record's
spread base, is not a value. -/
def mentions : Nat → Expr → List String
  | 0, _ => ["?"]
  | n + 1, .mk k _ =>
    let go := mentions n
    let blk : Block → List String := fun
      | .mk ss t _ => (ss.flatMap fun
          | .let_ _ _ e _ => go e
          | .require e _ => go e
          | .requireLet _ e _ => go e) ++ go t
    let dom : Binder → List String := fun
      | .mk _ (.in_ e) _ => go e
      | .mk _ (.type _) _ => []
    let args : List Arg → List String := fun as => as.flatMap fun | .mk _ v => go v
    match k with
    | .bool _ | .int _ | .hole => []
    | .selfValue => ["self"]
    | .path ⟨[x], _⟩ => [x.text]
    | .path _ => []
    | .field (.mk .selfValue _) f => ["self." ++ f.text]
    | .method (.mk .selfValue _) m as => ("self()." ++ m.text) :: args as
    | .field a _ | .unary _ a | .component a _ _ => go a
    | .tuple xs | .set xs | .seq xs => xs.flatMap go
    | .binary _ a b | .index a b | .range a b _ | .mapOf a b [] => go a ++ go b
    | .mapOf a b bs => go a ++ go b ++ bs.flatMap dom
    | .map es => es.flatMap fun (a, b) => go a ++ go b
    | .if_ c t o => go c ++ blk t ++ (o.map go).getD []
    | .block b => blk b
    | .struct _ _ fs base =>
      (fs.flatMap fun (x, e) => match e with | some e => go e | none => [x.text]) ++
        (match base with | some (.mk .selfValue _) | none => [] | some b => go b)
    | .method r _ as => go r ++ args as
    | .call c as => go c ++ args as
    | .quant _ bs b => bs.flatMap dom ++ blk b
    | .any bs (.arms as) => bs.flatMap dom ++ as.flatMap go
    | .any bs (.block b) => bs.flatMap dom ++ blk b
    | _ => ["?"]

/-- The live instances, and what has been consumed. -/
structure Handles where
  live : List (String × Origin) := []
  used : List String := []

/-- The name a `let` gives the returned instance. -/
def returnedName : Pattern → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | .mk (.tuple [.mk (.path ⟨[x], _⟩) _, _]) _ => some x.text
  | _ => none

/-- Names an expression may not mention outside the shapes the discipline reads: `self` as a
value, a handle field of `self`, a call of one of the actions `acts` (it yields a state, which
holds instances), an instance with an origin, a consumed instance, or an unread construct. -/
def touches (plain keyed acts : List String) (hs : Handles) (e : Expr) : Bool :=
  (mentions 256 e).any fun x =>
    x = "?" || x = "self" || (plain ++ keyed).any (fun f => x = "self." ++ f) ||
      acts.any (fun m => x = "self()." ++ m) || x ∈ hs.used ||
      (match Ident.lookup x hs.live with | some o => o ≠ .fresh | none => false)

/-- The names a `let` pattern binds, if it is a name or a tuple of names. -/
def patternNames : Pattern → Option (List String)
  | .mk (.path ⟨[x], _⟩) _ => some [x.text]
  | .mk (.tuple ps) _ => ps.foldr (fun p acc => match p, acc with
      | .mk (.path ⟨[x], _⟩) _, some xs => some (x.text :: xs)
      | _, _ => none) (some [])
  | _ => none

/-- The names the discipline tracks: every instance bound so far, and every key an instance
was taken at. Rebinding one would let a later name stand for another binding. -/
def Handles.tracked (hs : Handles) : List String :=
  hs.live.flatMap fun (x, o) => match o with | .key _ k => [x, k] | _ => [x]

def letHandles (bound plain keyed acts : List String) (mayMake : Bool) (hs : Handles) (p : Pattern)
    (e : Expr) : Except String Handles :=
  match patternNames p with
  | none => if hs.tracked.isEmpty then .ok hs else .error "pattern"
  | some xs => if xs.any (· ∈ hs.tracked) then .error "instance name rebound" else
  let consume (key : String) (o : Origin) : Except String Handles :=
    if key ∈ hs.used then .error ("instance used twice: " ++ key) else
    match returnedName p with
    | some x => .ok { live := (x, o) :: hs.live, used := key :: hs.used }
    | none => .error "operation result pattern"
  let other : Except String Handles :=
    if touches plain keyed acts hs e then .error "unsupported use of an instance" else .ok hs
  -- The receiver an operation consumes, or a value moved by `let`: `self.F`, `self.F[k]`, a
  -- local instance.
  let take (r : Expr) (otherwise : Except String Handles) : Except String Handles :=
    match selfField r, r with
    | some f, _ => if f ∈ plain then consume ("self." ++ f) (.field f) else otherwise
    | none, .mk (.index b k) _ =>
      match selfField b, localName k with
      | some f, some kx => if f ∈ keyed then consume ("self." ++ f ++ "[" ++ kx ++ "]") (.key f kx) else otherwise
      | some f, none => if f ∈ keyed then .error "instance key" else otherwise
      | none, _ => otherwise
    | none, _ => match localName r with
      | some x => match Ident.lookup x hs.live with
        | some o => if x ∈ hs.used then .error ("instance used twice: " ++ x) else consume x o
        | none => otherwise
      | none => otherwise
  match e with
  | .mk (.method r _ as) _ =>
    if as.any (fun | .mk _ v => touches plain keyed acts hs v) then .error "unsupported use of an instance"
    else take r other
  | .mk (.call (.mk (.path ⟨[i, _], _⟩) _) _) _ =>
    if i.text ∈ bound then
      if !mayMake then .error "instance made outside init" else
      match returnedName p with
      | some x => .ok { hs with live := (x, .fresh) :: hs.live }
      | none => .error "operation result pattern"
    else other
  -- `let y = x` moves a local instance. A field of `self` is not moved this way: it only
  -- receives operations or is put back, as the Rust lowering requires.
  | _ => match localName e with
    | some _ => take e other
    | none => other

/-- The field `fname` of the tail record gets `e`: an instance at its own origin, a table
update at the key it was taken from, `self.F` at `F`, or a value that touches no instance
(`bad` says which do). -/
def fieldOk (plain keyed : List String) (live : List (String × Origin)) (bad : Expr → Bool)
    (fname : String) (e : Expr) : Bool :=
  match localName e with
  | some x => match Ident.lookup x live with
    | some o => o = .fresh || o = .field fname
    | none => !bad e
  | none => match e with
    | .mk (.method b u [.mk _ k, .mk _ v]) _ =>
      match selfField b, localName v with
      | some g, some x =>
        if u.text = "update" ∧ g ∈ keyed then
          match Ident.lookup x live with
          | some o => g = fname && (o = .fresh || some o = (localName k).map (.key g ·)) && !bad k
          | none => !bad e
        else !bad e
      | _, _ => !bad e
    | _ => match selfField e with
      | some g => if g ∈ plain ∨ g ∈ keyed then g = fname else true
      | none => !bad e

/-- The tail record puts the instance with origin `o` back. -/
def placed (fs : List (Ident × Option Expr)) (x : String) : Origin → Bool
  | .fresh => true
  | .field f => fs.any fun (n, e) => n.text = f && match e with
    | some e => localName e = some x
    | none => n.text = x
  | .key f k => fs.any fun (n, e) => n.text = f && match e with
    | some (.mk (.method b u [.mk _ kk, .mk _ v]) _) =>
      selfField b = some f && u.text = "update" && localName kk = some k && localName v = some x
    | _ => false

def blockHandles (bound plain keyed acts : List String) (mayMake : Bool) : Block → Option String
  | .mk ss t _ =>
    let step := fun (acc : Except String Handles) (st : Stmt) => match acc, st with
      | .ok hs, .let_ p _ e _ => letHandles bound plain keyed acts mayMake hs p e
      | .ok hs, .require e _ | .ok hs, .requireLet _ e _ =>
        if touches plain keyed acts hs e then .error "unsupported use of an instance" else .ok hs
      | acc, _ => acc
    match ss.foldl step (.ok {}) with
    | .error w => some w
    | .ok hs =>
      let live := hs.live.filter fun (x, _) => x ∉ hs.used
      -- Instances placed by the record are checked by `fieldOk`; everything else touching one
      -- is refused.
      let bad := touches plain keyed acts { hs with live := live }
      match t with
      | .mk (.struct _ _ fs base) _ =>
        if (match base with | some (.mk .selfValue _) | none => false | some b => bad b) then
          some "unsupported use of an instance"
        else if !(fs.all fun (n, e) => fieldOk plain keyed live bad n.text ((e.getD (.mk (.path ⟨[n], n.span⟩) n.span))))
        then some "instance put in the wrong place"
        else if !(live.all fun (x, o) => placed fs x o) then some "instance not put back"
        else none
      | _ =>
        -- A tail that is not a record may yield `self` or call actions (`any` arms): the
        -- state it yields holds the instances, unmoved.
        if live.any (fun (_, o) => o ≠ .fresh) then some "instance not put back"
        else if touches plain keyed [] { hs with live := live } t &&
          !(match t with | .mk .selfValue _ => true | _ => false) then some "unsupported use of an instance"
        else none

/-- The methods `self` calls from a body. -/
def selfCalls (f : FnItem) : List String :=
  (mentions 256 (.mk (.block f.body) f.span)).filterMap fun x =>
    if x.startsWith "self()." then some (x.drop 7).toString else none

/-- The methods reachable from `next` by calls on `self`. -/
def stepReach (methods : List FnItem) (next : String) : List String :=
  let grow := fun (acc : List String) =>
    acc ++ (acc.flatMap fun m => (methods.find? (·.name.text = m)).map selfCalls |>.getD []).filter (· ∉ acc)
  (List.range (methods.length + 1)).foldl (fun acc _ => grow acc |>.eraseDups) [next]

/-- The discipline over every method: an action is checked by `blockHandles`, with
`I::new()` allowed only outside the step; a function may not touch an instance at all. -/
def methodsHandles (bound plain keyed : List String) (methods : List FnItem) (next : String) :
    Option String :=
  let acts := methods.filterMap fun f => if f.kind == .action then some f.name.text else none
  let step := stepReach methods next
  methods.findSome? fun f =>
    if f.kind == .action then blockHandles bound plain keyed acts (f.name.text ∉ step) f.body
    else if touches plain keyed acts {} (.mk (.block f.body) f.span) then some "instance in a function"
    else none

def readFrame (g : Graph) (m : String) : Res Frame := do
  let (unit, items) ← entryItems g
  itemsRead items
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
  let methods := items.foldr (fun it acc => match it with
    | .impl i => if i.ty.text = io.text ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
    | _ => acc) []
  let functions := items.filterMap fun | .fn f => some f | _ => none
  let structs := items.filterMap fun | .struct s => some s | _ => none
  -- Each implementation's record literals name its own struct; everything else, the state's.
  let bodies := items.flatMap fun
    | .impl i =>
      let own := (structs.find? (·.name.text = i.ty.text)).getD state
      i.items.map fun f => (own, Expr.mk (.block f.body) f.span)
    | .fn f => [(state, Expr.mk (.block f.body) f.span)]
    | _ => []
  match (bodies ++ bindings.map (state, ·.2.2)).findSome? (fun (st, e) => recordGap st 256 e) with
  | some g => .gap g
  | none => pure ()
  let bound ← mapM' (fun (i, h) => do
      let iface ← opt ("effect " ++ i.text) (items.findSome? fun
        | .trait t => if t.keyword == .effect ∧ t.name.text = i.text ∧ t.typeParams = [] then some t else none
        | _ => none)
      let st ← opt ("handler " ++ h.text) (structs.find? fun s => s.name.text = h.text ∧ s.typeParams = [])
      let ops ← opt ("implementation of " ++ i.text) (items.findSome? fun
        | .impl im =>
          if im.ty.text = h.text ∧ im.typeParams = [] ∧ im.traitPath.map (·.segments.map (·.text)) = some [i.text]
          then some im.items else none
        | _ => none)
      pure (i.text, (⟨iface, st, ops⟩ : EffectBinding)))
    (es.filterMap ModelEntry.handler?)
  let names := bound.map (·.1)
  -- A model that binds no effect has no instances to discipline.
  match if names = [] then none
      else methodsHandles names (plainHandles names state) (keyedHandles names state) methods nm.text with
  | some w => .gap (.frame ("handle discipline: " ++ w))
  | none => pure ()
  match (methods ++ functions).find? (fun f => isNat f.ret ∨ f.params.any fun | .mk _ t _ => isNat t) with
  | some f => .gap (.construct "Nat parameter or result" f.span)
  | none => pure ()
  let method := fun (n : String) => opt ("method " ++ n) (methods.find? (·.name.text = n))
  let init ← method im.text
  let next ← method nm.text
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

end SourceSem
