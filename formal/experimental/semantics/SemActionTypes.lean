import Surface.Syntax

/-!
# Expression checks for concrete effect actions (F0014)

Check source expressions against signatures before evaluation, including dead
branches and uncalled handler methods. This is a small fragment. Integer ranges
share the integer class (bounds are checked by evaluation). No inference failure,
including depth exhaustion, can serve as a successful check.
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
  | seq (elem : Ty)
  | set (elem : Ty)
  | map (key value : Ty)
  deriving BEq

/-- A tuple part is in scope but unavailable in subsequent domains of
the same binder list. A masked name must also hide outer names and constants. -/
abbrev Env := List (String × Option Ty)

structure Context where
  owner : StructItem
  aliases : List (String × TypeExpr)
  consts : List (String × TypeExpr)
  methods : List FnItem
  functions : List FnItem
  effects : List TraitItem
  integerConsts : List String
  finiteNames : List String

def Context.selfTy (c : Context) : Ty := .named c.owner.name.text

/-- Resolve aliases before comparing types. `Self` in an operation signature
denotes the interface at a call site and the concrete owner in an impl. -/
def resolve (aliases : List (String × TypeExpr)) (self : Ty) : Nat → TypeExpr → Option Ty
  | 0, _ => none
  | n + 1, .mk k _ => do
    let go := resolve aliases self n
    match k with
    | .range .. => return .integer
    | .tuple [a, b] => return .pair (← go a) (← go b)
    | .anyTrait ⟨[x], _⟩ [] => return .handle x.text
    | .path ⟨[x], _⟩ ts =>
      match x.text, ts with
      | "Self", [] => return self
      | "Bool", [] => return .boolean
      | "Int", [] | "Nat", [] => return .integer
      | "Seq", [t] => return .seq (← go t)
      | "Set", [t] => return .set (← go t)
      | "Map", [a, b] => return .map (← go a) (← go b)
      | name, [] =>
        if self == .handle name then return self
        guard (!fixedWidthName name)
        match aliases.lookup name with
        | some t => go t
        | none => return .named name
      | _, _ => none
    | _ => none

def Context.ty (c : Context) (t : TypeExpr) : Option Ty := resolve c.aliases c.selfTy 64 t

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

def finiteType (consts known : List String) : Nat → TypeExpr → Bool
  | 0, _ => false
  | n + 1, .mk k _ =>
    let go := finiteType consts known n
    match k with
    | .range lo hi _ => integerBound consts 64 lo && integerBound consts 64 hi
    | .tuple [a, b] => go a && go b
    | .path ⟨[x], _⟩ args =>
      match x.text, args with
      | "Bool", [] => true
      | "Set", [a] => go a
      | "Map", [a, b] => go a && go b
      | name, [] => !fixedWidthName name && name ∈ known
      | _, _ => false
    | _ => false

/-- Add a name only after all of its components are finite. A pass per
declaration suffices for any acyclic chain, without unfolding shared fields
repeatedly or treating a recursive component as finite. -/
def finiteClosure (consts : List String) (defs : List (String × List TypeExpr)) : List String :=
  let pass := fun (known : List String) => defs.foldl (fun names (name, ts) =>
    if name ∉ names && ts.all (finiteType consts names 64) then name :: names else names) known
  (List.range defs.length).foldl (fun names _ => pass names) []

def lookup (c : Context) (env : Env) (x : String) : Option Ty :=
  match env.lookup x with
  | some t => t
  | none => c.consts.lookup x >>= c.ty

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

/-- Bind left to right as in SemEval.bindPair. Lookup takes the newest name. -/
def bind : Env → Pattern → Ty → Option Env
  | env, .mk (.path ⟨[x], _⟩) _, t => some ((x.text, some t) :: env)
  | env, .mk .wild _, _ => some env
  | env, .mk (.tuple [x, y]) _, .pair a b => do
    bind (← bind env x a) y b
  | _, _, _ => none
termination_by structural _ _ t => t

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
      | .type a => do
        guard (finiteType c.integerConsts c.finiteNames 64 a)
        c.ty a
      | .in_ e => do
        let .set a ← go scope.domains e | none
        pure a
    let entries ← bind [] p t
    let visible ← match p with
      | .mk (.path ⟨[_], _⟩) _ => some entries
      | .mk (.tuple _) _ => some (entries.map fun (x, _) => (x, none))
      | _ => none
    return ⟨entries ++ scope.body, visible ++ scope.domains⟩

/-- Map comprehension keys are the binder itself or the tuple of bound
names in order. The environment stores them in reverse order. -/
def mapKey (outer : Env) (scope : BinderScope) (bs : List Binder) (key : Expr) : Bool :=
  match bs, key with
  | [.mk (.mk (.path ⟨[p], _⟩) _) _ _], .mk (.path ⟨[x], _⟩) _ => x.text == p.text
  | _, .mk (.tuple es) _ =>
    let names := (scope.body.take (scope.body.length - outer.length)).reverse.map Prod.fst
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

def argument (c : Context) (ev : Expr → Option Ty) (self : Ty) : Param × Arg → Bool
  | (.mk _ t _, .mk none e) => (resolve c.aliases self 64 t).any (fits ev · e)
  | _ => false

def call (c : Context) (ev : Expr → Option Ty) (pos : Position) (kind : FnKind) (self : Ty)
    (params : List Param) (result : TypeExpr) (args : List Arg) : Option Ty :=
  if (pos != .value || kind == .fn) &&
      params.length == args.length && (params.zip args).all (argument c ev self) then
    resolve c.aliases self 64 result
  else none

def operation (c : Context) (ev : Expr → Option Ty) (pos : Position) (name op : String)
    (receiver : Bool) (args : List Arg) : Option Ty := do
  let iface ← c.effects.find? (·.name.text == name)
  let t ← iface.items.find? (·.name.text == op)
  guard (t.selfParam.isSome == receiver)
  call c ev pos t.kind (.handle name) t.params t.ret args

def method (c : Context) (ev : Expr → Option Ty) (pos : Position) (recv : Ty) (name : String)
    (args : List Arg) : Option Ty := do
  match recv, name, args with
  | .handle i, _, _ => operation c ev pos i name true args
  | .named owner, _, _ =>
    guard (owner == c.owner.name.text)
    let f ← c.methods.find? (·.name.text == name)
    guard f.selfParam.isSome
    call c ev pos f.kind c.selfTy f.params f.ret args
  | .seq _, "len", [] => return .integer
  | .map k v, "update", [.mk none x, .mk none y] =>
    guard (fits ev k x && fits ev v y)
    return recv
  | _, _, _ => none

def record (c : Context) (ev : Expr → Option Ty) (env : Env)
    (fs : List (Ident × Option Expr)) (base : Option Expr) : Option Ty := do
  -- SemFrame.recordGap checks the owner, coverage and uniqueness of fields.
  if let some b := base then guard (ev b == some c.selfTy)
  for (name, value) in fs do
    let field ← c.owner.fields.find? (·.name.text == name.text)
    let want ← c.ty field.ty
    match value with
    | some e => guard (fits ev want e)
    | none => guard (lookup c env name.text == some want)
  return c.selfTy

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
    | .selfValue => return c.selfTy
    | .field base f =>
      guard (ev base == some c.selfTy)
      match c.owner.fields.find? (·.name.text == f.text) with
      | some d => c.ty d.ty
      | none =>
        let d ← c.owner.derived.find? (·.name.text == f.text)
        c.ty d.ret
    | .struct _ [] fs base => record c ev env fs base
    | .tuple [a, b] => return .pair (← ev a) (← ev b)
    | .index b i =>
      match ← ev b with
      | .map kt vt => guard (fits ev kt i); return vt
      | .seq t => guard (fits ev .integer i); return t
      | _ => none
    | .mapOf key value bs =>
      let scope ← extend bs
      guard (mapKey env scope bs key)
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
        call c ev pos f.kind c.selfTy f.params f.ret args
    | _ => none

def parameters (c : Context) (f : FnItem) : Option Env :=
  f.params.mapM fun | .mk x t _ => do return (x.text, some (← c.ty t))

def accepts (c : Context) (f : FnItem) : Bool :=
  match parameters c f, c.ty f.ret with
  | some env, some t => infer c 256 (bodyPosition f) env (.mk (.block f.body) f.span) == some t
  | _, _ => false

end ActionTypes
end SourceSem
