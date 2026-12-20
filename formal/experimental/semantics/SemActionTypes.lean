import Surface.Syntax

/-!
# Expression checks for concrete effect actions (F0014)

Check source expressions against signatures before evaluation, including dead
branches and uncalled handler methods. This is a small fragment. Integer ranges
share the integer class (bounds are checked by evaluation). Effect validation
requires a successful inference. The shared binder walk also uses positive
type facts, without requiring action inference for ordinary programs.
-/

namespace SourceSem

/-- Rust parses these exact names as integers before consulting local types
(lower.rs, BitVecType::from_str). Float names allow local declarations. -/
def fixedWidthName : String → Bool
  | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" => true
  | _ => false

namespace ActionTypes
open Surface

inductive Ty where
  | integer
  | boolean
  | named (name : String)
  | handle (iface : String)
  | pair (first second : Ty)
  /-- Domain shapes outside the effect expression fragment. -/
  | product (arity : Nat)
  | option (elem : Ty)
  | result (ok err : Ty)
  | seq (elem : Ty)
  | set (elem : Ty)
  | map (key value : Ty)
  deriving BEq

/-- A tuple part is in scope but unavailable in subsequent domains of
the same binder list. A masked name must also hide outer names and constants. -/
abbrev Env := List (String × Option Ty)

/-- A source type is resolved once, before erasing ranges for expression
comparison. Only nominal declarations are keys in the finiteness table. -/
structure Resolved where
  ty : Ty
  finite : Bool

structure Types where
  aliases : List (String × TypeExpr)
  nominal : List (String × Bool)
  integerConsts : List String
  /-- Ordinary domains need no effect expression grammar for bounds or tuples. -/
  ordinary : Bool := false
  /-- Include deferred declarations. A failed lookup of their storage
  must never fall through to the built-in of the same name. -/
  arities : List (String × Nat) := []

/-- Type domains keep the distinction between a range and the unbounded
integer types that expression comparison erases. Bounds use a constant
scope, without any of the local binders. -/
def integerBound (consts : List String) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ =>
    let go := integerBound consts n
    match k with
    | .int _ => true
    | .path ⟨[x], _⟩ => x.text ∈ consts
    | .unary .neg e => go e
    | .binary op a b => [BinaryOp.add, .sub, .mul, .div, .rem].contains op && go a && go b
    | _ => false

def Types.ofOwner (ts : Types) : Ty → Resolved
  | .named x => ⟨.named x, (ts.nominal.lookup x).getD false⟩
  | t => ⟨t, false⟩

/-- The owner of a type occurrence belongs to its declaration. A global
alias, constant, or free signature has no implicit owner. In particular a
declaration spelled `Self` cannot bind an occurrence of the reserved name. -/
def Types.resolve (ts : Types) (owner : Option Ty) : Nat → TypeExpr → Option Resolved
  | 0, _ => none
  | n + 1, .mk k _ => do
    let go := ts.resolve owner n
    match k with
    | .range lo hi _ =>
      guard (ts.ordinary || (integerBound ts.integerConsts 64 lo && integerBound ts.integerConsts 64 hi))
      return ⟨.integer, true⟩
    | .tuple [x, y] =>
      let a ← go x
      let b ← go y
      return ⟨.pair a.ty b.ty, a.finite && b.finite⟩
    | .tuple ts' =>
      guard ts.ordinary
      let fields ← ts'.mapM go
      return ⟨.product fields.length, fields.all (·.finite)⟩
    | .anyTrait ⟨[x], _⟩ [] => return ⟨.handle x.text, false⟩
    | .path ⟨[⟨"Self", _⟩], _⟩ [] => return ts.ofOwner (← owner)
    | .path ⟨[x], _⟩ args =>
      -- Rust resolves local generic declarations before every built-in
      -- (lower.rs, ty). Only parameter-independent storage is available.
      if let some arity := ts.arities.lookup x.text then
        guard (arity == args.length)
        if arity != 0 then
          guard ts.ordinary
          let _ ← args.mapM go
          match ts.aliases.lookup x.text with
          | some target => return ← ts.resolve none n target
          | none => return ⟨.named x.text, ← ts.nominal.lookup x.text⟩
      match x.text, args with
      | "Bool", [] => return ⟨.boolean, true⟩
      | "Int", [] | "Nat", [] => return ⟨.integer, false⟩
      | "Option", [t] =>
        guard ts.ordinary
        let a ← go t
        return ⟨.option a.ty, a.finite⟩
      | "Result", [ok, err] =>
        guard ts.ordinary
        let a ← go ok
        let b ← go err
        return ⟨.result a.ty b.ty, a.finite && b.finite⟩
      | "Seq", [t] => return ⟨.seq (← go t).ty, false⟩
      | "Set", [t] =>
        let a ← go t
        return ⟨.set a.ty, a.finite⟩
      | "Map", [k, v] =>
        let a ← go k
        let b ← go v
        return ⟨.map a.ty b.ty, a.finite && b.finite⟩
      | name, [] =>
        guard (!fixedWidthName name)
        if owner == some (.handle name) then return ⟨.handle name, false⟩
        match ts.aliases.lookup name with
        | some t => ts.resolve none n t
        | none => return ⟨.named name, ← ts.nominal.lookup name⟩
      | _, _ => none
    | _ => none

def Types.ty (ts : Types) (owner : Option Ty) (t : TypeExpr) :=
  (ts.resolve owner 64 t).map Resolved.ty

/-- The least fixed point on declared nominal types. Recursive components
cannot justify their own finiteness. Aliases are expanded by the same
resolver used at every use site and never contribute a nominal identity. -/
def typesFor (aliases consts : List (String × TypeExpr))
    (defs : List (String × List TypeExpr)) (ordinary : Bool)
    (arities : List (String × Nat)) : Types :=
  let initial : Types := ⟨aliases, defs.map (·.1, false), [], ordinary, arities⟩
  let ints := consts.filterMap fun (x, t) =>
    if initial.ty none t == some .integer then some x else none
  let pass := fun (ts : Types) =>
    let table := defs.map fun (x, fields) =>
      (x, fields.all fun t => (ts.resolve none 64 t).any (·.finite))
    { ts with nominal := table }
  (List.range defs.length).foldl (fun ts _ => pass ts) { initial with integerConsts := ints }

/-- Owner and receiver are distinct: a static method can use the type
`Self`, while only a method taking a receiver can read the value `self`. -/
inductive Owner where
  | free
  | record (st : StructItem)
  | nominal (name : String)

def Owner.ty : Owner → Option Ty
  | .free => none
  | .record st => some (.named st.name.text)
  | .nominal name => some (.named name)

structure Context where
  owner : Owner
  receiver : Bool
  state : StructItem
  types : Types
  consts : List (String × TypeExpr)
  methods : List FnItem
  functions : List FnItem
  effects : List TraitItem

def Context.ty (c : Context) := c.types.ty c.owner.ty

def Context.domain (c : Context) (t : TypeExpr) : Option Ty := do
  let r ← c.types.resolve c.owner.ty 64 t
  guard r.finite
  return r.ty

def lookup (c : Context) (env : Env) (x : String) : Option Ty :=
  match env.lookup x with
  | some t => t
  | none => c.consts.lookup x >>= c.types.ty none

abbrev Infer := Env → Expr → Option Ty

/-- Rust lowers a step and a direct action binding separately from a value.
Only a step can pass step position down to branches and block tails.
`one_of` additionally requires a single name for its result. -/
inductive Position where
  | value
  | step
  | binding (named : Bool)
  deriving BEq

def bodyPosition (f : FnItem) : Position :=
  if f.kind == .action then .step else .value

def initializerPosition : Position → Pattern → Position
  | .step, .mk (.path ⟨[_], _⟩) _ => .binding true
  | .step, _ => .binding false
  | _, _ => .value

/-- Empty collection literals take their element type from the destination. -/
def fits (infer : Expr → Option Ty) (ty : Ty) (e : Expr) : Bool :=
  match ty, e with
  | .set _, .mk (.set []) _ | .seq _, .mk (.seq []) _ => true
  | _, _ => infer e == some ty

mutual
  /-- Left to right, as in SemEval.bindPair. A missing type occurs only
  when walking ordinary syntax outside the effect inference fragment. -/
  def bindPattern (env : Env) (p : Pattern) (t : Option Ty) : Option Env :=
    match p with
    | .mk (.path ⟨[x], _⟩) _ => some ((x.text, t) :: env)
    | .mk .wild _ => some env
    | .mk (.tuple ps) _ =>
      match t with
      | some (.pair a b) => match ps with
        | [x, y] => do bindPattern (← bindPattern env x (some a)) y (some b)
        | _ => none
      | shape => do
        guard (shape.isNone || shape == some (.product ps.length))
        bindParts env ps
    | _ => none
  termination_by structural p

  def bindParts (env : Env) : List Pattern → Option Env
    | [] => some env
    | p :: ps => do bindParts (← bindPattern env p none) ps
  termination_by structural ps => ps
end

def bind (env : Env) (p : Pattern) (t : Ty) := bindPattern env p (some t)

def binderEntries (p : Pattern) (t : Option Ty) : Option Env :=
  match p with
  | .mk (.path ⟨[_], _⟩) _ | .mk (.tuple _) _ => bindPattern [] p t
  | _ => none

def statement (c : Context) (pos : Position) (go : Position → Infer) (env : Env) : Stmt → Option Env
  | .let_ p annotation e _ => do
    let init := go (initializerPosition pos p) env
    let t ← match annotation with
      | none => init e
      | some a => do
        let expected ← c.ty a
        guard (fits init expected e)
        pure expected
    bind env p t
  | .require e _ => do
    guard (pos == .step)
    guard (go .value env e == some .boolean)
    return env
  | .requireLet .. => none

/-- A binder list exposes tuple parts to the body, including any nested
binder list, but only whole names to subsequent domains (lower.rs, binders_over). -/
structure BinderScope where
  body : Env
  domains : Env

def binder (c : Context) (go : Infer) (scope : BinderScope) : Binder → Option BinderScope
  | .mk p dom _ => do
    let t ← match dom with
      | .type a => c.domain a
      | .in_ e => do
        let .set a ← go scope.domains e | none
        pure a
    let entries ← binderEntries p (some t)
    let visible := match p with
      | .mk (.tuple _) _ => entries.map fun (x, _) => (x, none)
      | _ => entries
    return ⟨entries ++ scope.body, visible ++ scope.domains⟩

/-- Map comprehension keys are the binder itself or the tuple of bound
names in order. The environment stores them in reverse order. -/
def mapKey (outer inner : Env) (bs : List Binder) (key : Expr) : Bool :=
  match bs, key with
  | [.mk (.mk (.path ⟨[p], _⟩) _) _ _], .mk (.path ⟨[x], _⟩) _ => x.text == p.text
  | _, .mk (.tuple es) _ =>
    let names := (inner.take (inner.length - outer.length)).reverse.map Prod.fst
    let keyNames := es.mapM fun
      | .mk (.path ⟨[x], _⟩) _ => some x.text
      | _ => none
    keyNames == some names
  | _, _ => false

def binary (op : BinaryOp) (a b : Ty) : Option Ty :=
  match op, a, b with
  | .eq, _, _ | .ne, _, _ => if a == b then some .boolean else none
  | .lt, .integer, .integer | .le, .integer, .integer
  | .gt, .integer, .integer | .ge, .integer, .integer => some .boolean
  | .add, .integer, .integer | .sub, .integer, .integer | .mul, .integer, .integer
  | .rem, .integer, .integer | .div, .integer, .integer => some .integer
  | .or, .boolean, .boolean | .and, .boolean, .boolean
  | .implies, .boolean, .boolean => some .boolean
  | .concat, .seq x, .seq y => if x == y then some a else none
  | .in_, _, .set t => if a == t then some .boolean else none
  | _, _, _ => none

def argument (c : Context) (ev : Expr → Option Ty) (self : Option Ty) : Param × Arg → Bool
  | (.mk _ t _, .mk none e) => (c.types.ty self t).any (fits ev · e)
  | _ => false

def call (c : Context) (ev : Expr → Option Ty) (pos : Position) (kind : FnKind) (self : Option Ty)
    (params : List Param) (result : TypeExpr) (args : List Arg) : Option Ty :=
  if (pos != .value || kind == .fn) &&
      params.length == args.length && (params.zip args).all (argument c ev self) then
    c.types.ty self result
  else none

def operation (c : Context) (ev : Expr → Option Ty) (pos : Position) (name op : String)
    (receiver : Bool) (args : List Arg) : Option Ty := do
  let iface ← c.effects.find? (·.name.text == name)
  let t ← iface.items.find? (·.name.text == op)
  guard (t.selfParam.isSome == receiver)
  call c ev pos t.kind (some (.handle name)) t.params t.ret args

def method (c : Context) (ev : Expr → Option Ty) (pos : Position) (recv : Ty) (name : String)
    (args : List Arg) : Option Ty := do
  match recv, name, args with
  | .handle i, _, _ => operation c ev pos i name true args
  | .named owner, _, _ =>
    guard (c.owner.ty == some (.named owner))
    let f ← c.methods.find? (·.name.text == name)
    guard f.selfParam.isSome
    call c ev pos f.kind c.owner.ty f.params f.ret args
  | .seq _, "len", [] => return .integer
  | .map k v, "update", [.mk none x, .mk none y] =>
    guard (fits ev k x && fits ev v y)
    return recv
  | _, _, _ => none

def record (c : Context) (ev : Expr → Option Ty) (env : Env)
    (fs : List (Ident × Option Expr)) (base : Option Expr) : Option Ty := do
  -- SemFrame.recordGap checks the owner, coverage and uniqueness of fields.
  let .record st := c.owner | none
  if let some b := base then guard (ev b == c.owner.ty)
  for (name, value) in fs do
    let field ← st.fields.find? (·.name.text == name.text)
    let want ← c.ty field.ty
    match value with
    | some e => guard (fits ev want e)
    | none => guard (lookup c env name.text == some want)
  c.owner.ty

def same (ev : Expr → Option Ty) : List Expr → Option Ty
  | [] => none
  | e :: es => do
    let first ← ev e
    guard (es.all (fits ev first))
    return first

def infer (c : Context) : Nat → Position → Infer
  | 0 => fun _ _ _ => none
  | n + 1 => fun pos env (.mk k span) => do
    let go := infer c n .value
    let ev := go env
    -- A direct binding permits the call itself, never actions inside its
    -- receiver, arguments, or a nested value-producing block or conditional.
    let branch := infer c n (if pos == .step then .step else .value)
    let block := fun xs b => branch xs (.mk (.block b) span)
    let extend := fun bs => List.foldlM (binder c go) (BinderScope.mk env env) bs
    match k with
    | .bool _ => return .boolean
    | .int _ => return .integer
    | .path ⟨[x], _⟩ => lookup c env x.text
    | .selfValue => guard c.receiver; c.owner.ty
    | .field base f =>
      let .named name ← ev base | none
      -- A typed parameter can denote the selected state. Resolve the
      -- field on its type without giving the free function a receiver.
      let st ← match c.owner with
        | .record s => if name == s.name.text then some s else none
        | .free => if name == c.state.name.text then some c.state else none
        | .nominal _ => none
      match st.fields.find? (·.name.text == f.text) with
      | some d => c.types.ty none d.ty
      | none =>
        let d ← st.derived.find? (·.name.text == f.text)
        c.types.ty (some (.named name)) d.ret
    | .struct _ [] fs base => record c ev env fs base
    | .tuple [a, b] => return .pair (← ev a) (← ev b)
    | .index b i =>
      match ← ev b with
      | .map kt vt => guard (fits ev kt i); return vt
      | .seq t => guard (fits ev .integer i); return t
      | _ => none
    | .mapOf key value bs =>
      let scope ← extend bs
      guard (mapKey env scope.body bs key)
      return .map (← go scope.body key) (← go scope.body value)
    | .seq es => return .seq (← same ev es)
    | .set es => return .set (← same ev es)
    | .unary op e =>
      let t := if op == .neg then Ty.integer else .boolean
      guard (fits ev t e)
      return t
    | .binary op a b => binary op (← ev a) (← ev b)
    | .block (.mk ss tail _) =>
      let scope ← ss.foldlM (statement c pos (infer c n)) env
      branch scope tail
    | .if_ cond yes (some no) =>
      guard (fits ev .boolean cond)
      let t ← block env yes
      guard (fits (branch env) t no)
      return t
    | .any bs body =>
      guard (pos == .step)
      let scope ← extend bs
      match body with
      | .arms es => same (branch scope.body) es
      | .block b => block scope.body b
    | .quant q bs b =>
      guard (pos != .step)
      guard (q == .all || q == .exists_)
      guard ((← go (← extend bs).body (.mk (.block b) span)) == .boolean)
      return .boolean
    | .method r op args => method c ev pos (← ev r) op.text args
    | .call (.mk (.path ⟨[i, op], _⟩) _) args => operation c ev pos i.text op.text false args
    | .call (.mk (.path ⟨[name], _⟩) _) args =>
      match name.text, args with
      | "one_of", [.mk none xs] =>
        guard (pos == .binding true)
        let .set t ← ev xs | none
        return t
      | "one_of", _ => none
      | _, _ =>
        let f ← c.functions.find? (·.name.text == name.text)
        call c ev pos f.kind none f.params f.ret args
    | _ => none

def parameters (c : Context) (f : FnItem) : Option Env :=
  f.params.mapM fun | .mk x t _ => do return (x.text, some (← c.ty t))

/-- Check the terminal expression against its declaration just as at a
typed let. This supplies the existing contextual type for an empty set
or sequence without skipping preceding statements. -/
def resultFits (c : Context) (pos : Position) (env : Env) (t : Ty) : Block → Bool
  | .mk ss tail _ =>
    (ss.foldlM (statement c pos (infer c 255)) env).any fun scope =>
      fits (infer c 255 pos scope) t tail

def accepts (c : Context) (f : FnItem) : Bool :=
  match parameters c f, c.ty f.ret with
  | some env, some t => resultFits c (bodyPosition f) env t f.body
  | _, _ => false

end ActionTypes
end SourceSem
