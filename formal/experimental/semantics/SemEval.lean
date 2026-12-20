import SemFrame

/-!
# Expressions and actions (#531)

`eval` gives the value of a pure expression and `run` the ordered candidate states of an
action body, with a fault flag. Both recurse on explicit fuel. Exhausted fuel is the gap
`Gap.fuel`, never a fault. Faults are overflow, division by zero, a negative stored as
`Nat`, a sequence index out of range, and anything a faulting subexpression forces.

Boolean connectives, including `==>`, short-circuit left to right. `all` stops at the first
false element and `exists` at the first true one, in canonical order; a fault before that
point is a fault. Call arguments are evaluated, left to right, before the callee runs,
whether or not it reads them.

Whether a construct is in the fragment is decided by `support` before any of its operands
is evaluated, so a fault inside an operand never stands in for an unsupported construct.

`Nat` is a static property, as in the Rust lowering: a value crosses a `Nat` boundary where
its destination's declared type, or the static type of an `update` receiver, says `Nat`.
Static types come from `tyOf`, which follows the Rust rule that a valued `if` takes the
type of its first branch. Where that type is not known the construct is a gap.
-/

namespace SourceSem
open Surface

structure Ctx where
  frame : Frame
  consts : List (String × Val)

/-- Types as the Rust engine's `Type` has them, for this slice. A named type is referenced
by name and read from the frame when a value is checked, as `Plan::Def` does, so recursive
types need no unfolding here. -/
inductive VTy where
  | bool | int | nat
  | range (lo hi : Int)
  | atoms (domain : String)
  | variant (name : String)
  | state
  | set (elem : VTy)
  | seq (elem : VTy)
  | map (key val : VTy)
  /-- An instance of a bound effect interface: a value of its handler struct. -/
  | handler (iface : String)
  /-- A pair, as a handler operation returns its next instance and a result. -/
  | pair (a b : VTy)
  deriving DecidableEq

/-- `Int`, `Nat` and ranges: the integer types, which an `if` widens to `Int`. -/
def VTy.intLike : VTy → Bool
  | .int | .nat | .range _ _ => true
  | _ => false

/-- Local values, and the static type of each local where it is known. -/
structure Env where
  locals : List (String × Val)
  self : Option Val
  tys : List (String × Option VTy)

def Env.bind (env : Env) (x : String) (v : Val) (t : Option VTy) : Env :=
  { env with locals := (x, v) :: env.locals, tys := (x, t) :: env.tys }

/-- The context in which a bound handler's operations run: its struct is the record type
`Self` and `self` read, and its operations are the methods. -/
def handlerCtx (ctx : Ctx) (i : String) : Option Ctx :=
  (Ident.lookup i ctx.frame.bound).map fun b =>
    { ctx with frame := { ctx.frame with state := b.struct, methods := b.ops } }

/-- A handler operation of a bound interface, by name. -/
def handlerOp? (ctx : Ctx) (i op : String) : Option FnItem :=
  (Ident.lookup i ctx.frame.bound).bind fun b =>
    b.ops.find? fun f => f.name.text = op ∧ f.kind == .action

/-- A type read in a handler's context, seen from outside it: its `Self` is the instance. -/
def VTy.lift (i : String) : VTy → VTy
  | .state => .handler i
  | .pair a b => .pair (a.lift i) (b.lift i)
  | t => t

/-- A pair value. Its record type name is empty, which no source struct can have. -/
def pairVal (a b : Val) : Val := .record "" ["0", "1"] (.ofList [a, b])

def indexOf (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (indexOf x ys).map (· + 1)

def ctorDecl? (ctx : Ctx) (t : String) (i : Nat) : Option CtorDecl :=
  (Ident.lookup t ctx.frame.ctors).bind (·[i]?)

/-- A constructor named without arguments must have no payload. -/
def nullary (ctx : Ctx) (t : String) (i : Nat) (x : String) : Res Val :=
  match ctorDecl? ctx t i with
  | some ⟨_, .none, _⟩ => .ok (.ctor t i .nil)
  | _ => .gap (.name x)

/-- The variant constructor a call names, with its positional payload types. -/
def ctorCall? (ctx : Ctx) : List Ident → Option (String × Nat × List TypeExpr)
  | [c] => ctx.frame.ctors.findSome? fun (t, cs) => (indexOf c.text (cs.map (·.name.text))).bind fun i =>
      match cs[i]? with
      | some ⟨_, .positional tys, _⟩ => some (t, i, tys)
      | _ => none
  | [t, c] => (Ident.lookup t.text ctx.frame.ctors).bind fun cs =>
      (indexOf c.text (cs.map (·.name.text))).bind fun i =>
        match cs[i]? with
        | some ⟨_, .positional tys, _⟩ => some (t.text, i, tys)
        | _ => none
  | _ => none

/-- A single-segment name: a local, then a constant, a variant constructor, an atom label. -/
def resolveName (ctx : Ctx) (env : Env) (x : String) : Res Val :=
  match Ident.lookup x env.locals with
  | some v => .ok v
  | none => match Ident.lookup x ctx.consts with
    | some v => .ok v
    | none =>
      match ctx.frame.variants.findSome? (fun (t, cs) => (indexOf x cs).map (t, ·)) with
      | some (t, i) => nullary ctx t i x
      | none =>
        match ctx.frame.domains.findSome? (fun (d, ls) => (indexOf x ls).map (Val.atom d ·)) with
        | some v => .ok v
        | none => .gap (.name x)

def qualified (ctx : Ctx) (t c : String) : Res Val :=
  match (Ident.lookup t ctx.frame.variants).bind (indexOf c) with
  | some i => nullary ctx t i c
  | none => .gap (.name (t ++ "::" ++ c))

def patternName : Pattern → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

/-- A literal range endpoint: an integer literal in signed 64 bits, possibly negated, with
the negation checked. Anything else is a gap. -/
def literalInt : Nat → Expr → Res Int
  | 0, _ => .gap .fuel
  | _ + 1, .mk (.int n) s => if inRange n then .ok n else .gap (.construct "literal" s)
  | n + 1, .mk (.unary .neg e) _ => do checkedInt (-(← literalInt n e))
  | _ + 1, .mk _ s => .gap (.construct "range bounds" s)

/-- The inclusive integer bounds of a range type. An exclusive upper bound is replaced by
its checked predecessor, so `0..MIN` overflows. -/
def boundOf (lo hi : Expr) (inc : Bool) : Res (Int × Int) := do
  let a ← literalInt 4 lo
  let b ← literalInt 4 hi
  let top ← if inc then pure b else checkedInt (b - 1)
  pure (a, top)

def ascending (lo hi : Int) (inclusive : Bool) : List Val :=
  let top := if inclusive then hi + 1 else hi
  (List.range (top - lo).toNat).map fun (k : Nat) => Val.int (lo + Int.ofNat k)

def typeName? : TypeExpr → Option String
  | .mk (.path ⟨[x], _⟩ []) _ => some x.text
  | _ => none

/-- The integers of a literal range type, ascending. Computed endpoints are a gap. -/
def rangeDomain : TypeExpr → Res (List Val)
  | .mk (.range lo hi inc) _ => do
    let (a, b) ← boundOf lo hi inc
    pure (ascending a b true)
  | .mk _ s => .gap (.construct "alias target" s)

/-- The canonical elements of a scalar type used as a binder domain. A literal range alias
denotes its range. -/
def scalarDomain (ctx : Ctx) : TypeExpr → Res (List Val)
  | t@(.mk (.path ⟨[x], _⟩ []) _) =>
    match Ident.lookup x.text ctx.frame.domains, Ident.lookup x.text ctx.frame.variants,
        Ident.lookup x.text ctx.frame.aliases with
    | some ls, _, _ => .ok ((List.range ls.length).map (Val.atom x.text ·))
    | none, some cs, _ =>
      if (Ident.lookup x.text ctx.frame.ctors).all (·.all fun | ⟨_, .none, _⟩ => true | _ => false) then
        .ok ((List.range cs.length).map (Val.ctor x.text · .nil))
      else .gap (.construct "variant domain" (match t with | .mk _ s => s))
    | none, none, some target => rangeDomain target
    | none, none, none =>
      if x.text = "Bool" then .ok [.bool false, .bool true]
      else .gap (.construct "binder type" (match t with | .mk _ s => s))
  | t@(.mk (.range _ _ _) _) => rangeDomain t
  | .mk _ s => .gap (.construct "binder type" s)

/-- The canonical elements of a type used as a binder domain: a scalar type's, or the pairs
of two scalar types' in lexicographic order, which is the Rust engine's order on tuples. -/
def typeDomain (ctx : Ctx) : TypeExpr → Res (List Val)
  | .mk (.tuple [a, b]) _ => do
    let xs ← scalarDomain ctx a
    let ys ← scalarDomain ctx b
    pure (xs.flatMap fun x => ys.map (pairVal x))
  | t => scalarDomain ctx t

/-- The type a declared type denotes. Unknown types, and ranges whose bounds do not
evaluate, are `none`. -/
def ofTypeAt (ctx : Ctx) : Nat → TypeExpr → Option VTy
  | 0, _ => none
  | n + 1, .mk (.path ⟨[x], _⟩ []) _ =>
    if x.text = "Nat" then some .nat
    else if x.text = "Int" then some .int
    else if x.text = "Bool" then some .bool
    else if x.text = "Self" ∨ x.text = ctx.frame.state.name.text then some .state
    else match Ident.lookup x.text ctx.frame.aliases with
      | some t@(.mk (.range _ _ _) _) => ofTypeAt ctx n t
      | some _ => none
      | none =>
        if (Ident.lookup x.text ctx.frame.domains).isSome then some (.atoms x.text)
        else if (Ident.lookup x.text ctx.frame.variants).isSome then some (.variant x.text)
        else none
  | n + 1, .mk (.path ⟨[m], _⟩ [k, v]) _ =>
    if m.text = "Map" then do pure (.map (← ofTypeAt ctx n k) (← ofTypeAt ctx n v)) else none
  | _ + 1, .mk (.anyTrait ⟨[i], _⟩ []) _ =>
    if (Ident.lookup i.text ctx.frame.bound).isSome then some (.handler i.text) else none
  | n + 1, .mk (.tuple [a, b]) _ => do pure (.pair (← ofTypeAt ctx n a) (← ofTypeAt ctx n b))
  | n + 1, .mk (.path ⟨[m], _⟩ [e]) _ =>
    if m.text = "Set" then (ofTypeAt ctx n e).map .set
    else if m.text = "Seq" then (ofTypeAt ctx n e).map .seq
    else none
  | _ + 1, .mk (.range lo hi inc) _ =>
    match boundOf lo hi inc with
    | .ok (a, b) => some (.range a b)
    | _ => none
  | _, _ => none

def ofType (ctx : Ctx) : TypeExpr → Option VTy := ofTypeAt ctx 8

/-- Which leaves a check reads: `nat` is the Rust lowering's `ToNat` boundary, a negative
integer in a `Nat` position faulting; `range` is the engine's type check (`Plan`), an
integer outside a range position failing. -/
inductive Mode where
  | nat | range
  deriving DecidableEq

/-- `f` on every element, stopping at the first that does not hold. -/
def allOk {α} (f : α → Res Bool) : List α → Res Bool
  | [] => .ok true
  | x :: xs => do if ← f x then allOk f xs else pure false

/-- A value against a type, one case per type constructor and its components, mirroring
the Rust engine's `Plan`: `Range` at range leaves, `Def` through a variant's payloads and the
state's fields, `Elements` through a set or sequence, `Map` through every key and every
value. `Nat` leaves are read in `nat` mode. A value whose shape does not fit the type is a
gap: no case accepts by default (`checkValue_fits`). -/
def checkValue (ctx : Ctx) (m : Mode) : Nat → VTy → Val → Res Bool
  | 0, _, _ => .gap .fuel
  | _ + 1, .bool, .bool _ => .ok true
  | _ + 1, .int, .int _ => .ok true
  | _ + 1, .nat, .int z => if m = .nat ∧ z < 0 then .fault else .ok true
  | _ + 1, .range a b, .int z => .ok (m = .nat || (decide (a ≤ z) && decide (z ≤ b)))
  | _ + 1, .atoms d, .atom d' _ => if d = d' then .ok true else .gap (.frame "value shape")
  | n + 1, .variant t, .ctor t' i args =>
    if t ≠ t' then .gap (.frame "value shape") else
    match ctorDecl? ctx t i, args.toList with
    | some ⟨_, .none, _⟩, [] => .ok true
    | some ⟨_, .positional tys, _⟩, vs =>
      if tys.length ≠ vs.length then .gap (.frame "payload arity") else
      allOk (fun (ty, v) => match ofType ctx ty with
          | some vt => checkValue ctx m n vt v
          | none => .gap (.frame "payload type"))
        (tys.zip vs)
    | _, _ => .gap (.frame "payload")
  | n + 1, .state, .record _ _ vs =>
    let fs := ctx.frame.state.fields
    if fs.length ≠ vs.toList.length then .gap (.frame "record arity") else
    allOk (fun ((d : FieldDecl), v) => match ofType ctx d.ty with
        | some vt => checkValue ctx m n vt v
        | none => .gap (.frame "field type"))
      (fs.zip vs.toList)
  | n + 1, .set t, .set xs => allOk (checkValue ctx m n t) xs.toList
  | n + 1, .seq t, .seq xs => allOk (checkValue ctx m n t) xs.toList
  | n + 1, .map k v, .map ks vs => do
    if ← allOk (checkValue ctx m n k) ks.toList then allOk (checkValue ctx m n v) vs.toList
    else pure false
  | n + 1, .handler i, w@(.record _ _ _) =>
    match handlerCtx ctx i with
    | some hc => checkValue hc m n .state w
    | none => .gap (.frame "effect binding")
  | n + 1, .pair a b, .record "" _ vs =>
    match vs.toList with
    | [x, y] => do if ← checkValue ctx m n a x then checkValue ctx m n b y else pure false
    | _ => .gap (.frame "pair arity")
  | _ + 1, _, _ => .gap (.frame "value shape")

/-- The outer shape a type admits. -/
def VTy.fits : VTy → Val → Bool
  | .bool, .bool _ | .int, .int _ | .nat, .int _ | .range _ _, .int _ | .atoms _, .atom _ _
  | .variant _, .ctor _ _ _ | .state, .record _ _ _ | .set _, .set _ | .seq _, .seq _
  | .map _ _, .map _ _ | .handler _, .record _ _ _ | .pair _ _, .record _ _ _ => true
  | _, _ => false

/-- No case of `checkValue` accepts a value whose shape does not fit the type, for every
type constructor. -/
theorem checkValue_fits {ctx : Ctx} {m : Mode} {n : Nat} {t : VTy} {v : Val} {b : Bool}
    (h : checkValue ctx m (n + 1) t v = .ok b) : t.fits v = true := by
  cases t <;> cases v <;> simp_all [checkValue, VTy.fits]

def checkDepth : Nat := 16

/-- Crossing into a destination of type `t` at a `ToNat` boundary. -/
def narrowV (ctx : Ctx) (t : VTy) (v : Val) : Res Val := do
  let _ ← checkValue ctx .nat checkDepth t v
  pure v

/-- Storing into a declared type. A destination type the slice does not know is a gap. -/
def narrow (ctx : Ctx) (t : TypeExpr) (v : Val) : Res Val :=
  match ofType ctx t with
  | some vt => narrowV ctx vt v
  | none => .gap (.construct "destination type" (match t with | .mk _ s => s))

def bindParams (ctx : Ctx) (env : Env) : List Param → List Val → Res Env
  | [], [] => .ok env
  | .mk x t _ :: ps, v :: vs => do
    let v ← narrow ctx t v
    bindParams ctx (env.bind x.text v (ofType ctx t)) ps vs
  | _, _ => .gap (.frame "argument count")

def allOf {α} (f : α → Res Val) : List α → Res Val
  | [] => .ok (.bool true)
  | v :: vs => match f v with
    | .ok (.bool true) => allOf f vs
    | .ok (.bool false) => .ok (.bool false)
    | .ok _ => .gap (.frame "quantifier body")
    | .fault => .fault
    | .gap g => .gap g

def anyOf {α} (f : α → Res Val) : List α → Res Val
  | [] => .ok (.bool false)
  | v :: vs => match f v with
    | .ok (.bool false) => anyOf f vs
    | .ok (.bool true) => .ok (.bool true)
    | .ok _ => .gap (.frame "quantifier body")
    | .fault => .fault
    | .gap g => .gap g

/-- `let (a, b) = e`: two names. -/
def pairNames : Pattern → Option (String × String)
  | .mk (.tuple [a, b]) _ => do pure ((← patternName a), (← patternName b))
  | _ => none

/-- Bind both names of a pair pattern to a pair value, each with its component's type. -/
def bindPair (env : Env) (xy : String × String) (t : Option VTy) (v : Val) : Option Env :=
  let ta := match t with | some (.pair a _) => some a | _ => none
  let tb := match t with | some (.pair _ b) => some b | _ => none
  match v with
  | .record "" _ vs => match vs.toList with
    | [x, y] => some ((env.bind xy.1 x ta).bind xy.2 y tb)
    | _ => none
  | _ => none

/-- The static type a `let` gives its name: the annotation, else the value's type. -/
def letTy (ctx : Ctx) (tyIn : Env → Expr → Option VTy) (env : Env) (ty : Option TypeExpr)
    (e : Expr) : Option VTy :=
  match ty with
  | some t => ofType ctx t
  | none => tyIn env e

/-- A block's statements in order. `let` binds, `require` is a gap in a pure block. -/
def blockWith (ctx : Ctx) (ev : Env → Expr → Res Val) (tyIn : Env → Expr → Option VTy) (env : Env) :
    List Stmt → Expr → Res Val
  | [], tail => ev env tail
  | .let_ p ty e s :: rest, tail =>
    match patternName p, ty.any isNat with
    | some x, false => do
      let v ← ev env e
      let v ← match ty with | some t => narrow ctx t v | none => pure v
      blockWith ctx ev tyIn (env.bind x v (letTy ctx tyIn env ty e)) rest tail
    | none, false =>
      match pairNames p, ty with
      | some xy, none => do
        let v ← ev env e
        match bindPair env xy (tyIn env e) v with
        | some env' => blockWith ctx ev tyIn env' rest tail
        | none => .gap (.construct "let pattern" s)
      | _, _ => .gap (.construct "let pattern" s)
    | _, _ => .gap (.construct "let pattern" s)
  | .require _ s :: _, _ => .gap (.construct "require in a pure block" s)
  | .requireLet _ _ s :: _, _ => .gap (.construct "require let" s)

def boolOf : Res Val → Res Bool
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "expected a Boolean")
  | .fault => .fault
  | .gap g => .gap g

def intOf : Val → Res Int
  | .int z => .ok z
  | _ => .gap (.frame "expected an integer")

def arith (op : BinaryOp) (x y : Int) (s : Span) : Res Val :=
  match op with
  | .add => add x y
  | .sub => sub x y
  | .mul => mul x y
  | .div => div x y
  | .rem => rem x y
  | .lt => .ok (.bool (decide (x < y)))
  | .le => .ok (.bool (decide (x ≤ y)))
  | .gt => .ok (.bool (decide (x > y)))
  | .ge => .ok (.bool (decide (x ≥ y)))
  | _ => .gap (.construct "operator" s)

def method? (ctx : Ctx) (kind : FnKind) (m : String) : Option FnItem :=
  ctx.frame.methods.find? fun f => f.name.text = m ∧ f.kind == kind ∧ f.selfParam.isSome

def function? (ctx : Ctx) (f : String) : Option FnItem :=
  ctx.frame.functions.find? fun x => x.name.text = f ∧ x.kind == .fn ∧ x.selfParam.isNone

/-- Assemble a state record in declaration order, from the written fields or the spread. -/
def assemble (ctx : Ctx) (decls : List FieldDecl) (written : List (String × Val)) (base : Option Val)
    (s : Span) : Res (List Val) :=
  mapM' (fun (d : FieldDecl) =>
      match Ident.lookup d.name.text written, base with
      | some v, _ => narrow ctx d.ty v
      | none, some (.record _ ns vs) =>
        match field d.name.text ns vs.toList with
        | some v => .ok v
        | none => .gap (.construct "spread" s)
      | none, _ => .gap (.construct "missing field" s))
    decls

def blockParts : Block → List Stmt × Expr
  | .mk ss t _ => (ss, t)

def argValue : Arg → Expr
  | .mk _ v => v

def binderParts : Binder → Option String × Domain
  | .mk p d _ => (patternName p, d)

/-- A table binder that names both parts of a pair, `(a, b)`, with two distinct names. -/
def pairBinder : Binder → Option (String × String × Domain)
  | .mk (.mk (.tuple [.mk (.path ⟨[a], _⟩) _, .mk (.path ⟨[b], _⟩) _]) _) d _ =>
    if a.text = b.text then none else some (a.text, b.text, d)
  | _ => none

/-- The parts of a pair-typed value's type. -/
def VTy.parts : Option VTy → Option VTy × Option VTy
  | some (.pair a b) => (some a, some b)
  | _ => (none, none)

/-- Nested binder environments, first binder outermost, each domain in canonical order. -/
def bindersWith (dom : Env → Domain → Res (List Val)) (domTy : Env → Domain → Option VTy) (env : Env) :
    List Binder → Res (List Env)
  | [] => .ok [env]
  | b :: bs =>
    match binderParts b with
    | (some x, d) => do
      let vs ← dom env d
      let envs ← mapM' (fun v => bindersWith dom domTy (env.bind x v (domTy env d)) bs) vs
      pure envs.flatten
    | (none, _) => .gap (.frame "binder pattern")

def isSelf : Expr → Bool
  | .mk .selfValue _ => true
  | _ => false

/-- An expression the Rust lowering types only from its context: an empty literal, or
branches that all are. -/
def needsContext : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ =>
    match k with
    | .set xs | .seq xs => xs.all (needsContext n)
    | .if_ _ (.mk _ t _) (some o) => needsContext n t && needsContext n o
    | .block (.mk [] t _) => needsContext n t
    | _ => false

/-- The element type of a binder domain. -/
def domainTyWith (ctx : Ctx) (tf : Expr → Option VTy) : Domain → Option VTy
  | .type t => ofType ctx t
  | .in_ (.mk (.range _ _ _) _) => some .int
  | .in_ e => match tf e with
    | some (.set t) => some t
    | _ => none

/-- The state field a name reads, with its declared type. -/
def stateField? (ctx : Ctx) (f : String) : Option FieldDecl :=
  ctx.frame.state.fields.find? (·.name.text = f)

/-- The static type of an expression, following the Rust lowering where `Nat` can differ:
arithmetic is `Nat` only when `+`, `*`, `/` or `%` joins a `Nat` with a natural operand, `-`
is always `Int`, and a valued `if` has the type of its first branch, widened to `Int` only
for integers that differ. `none` when the type is not known. -/
def tyOf (ctx : Ctx) : Nat → List (String × Option VTy) → Expr → Option VTy
  | 0, _, _ => none
  | n + 1, te, .mk k _ =>
    let blockTy := fun (ss : List Stmt) (t : Expr) =>
      let te' := ss.foldl (fun acc st => match st with
        | .let_ p ty e _ => match patternName p with
          | some x => (x, match ty with | some t => ofType ctx t | none => tyOf ctx n acc e) :: acc
          | none => acc
        | _ => acc) te
      tyOf ctx n te' t
    match k with
    | .bool _ => some .bool
    | .int _ => some .int
    | .path ⟨[x], _⟩ =>
      match Ident.lookup x.text te, Ident.lookup x.text ctx.frame.constTys with
      | some t, _ => t
      | none, some t => ofType ctx t
      | none, none =>
        match ctx.frame.variants.findSome? (fun (t, cs) => if x.text ∈ cs then some t else none),
            ctx.frame.domains.findSome? (fun (d, ls) => if x.text ∈ ls then some d else none) with
        | some t, _ => some (.variant t)
        | none, some d => some (.atoms d)
        | none, none => none
    | .path ⟨[t, _], _⟩ => some (.variant t.text)
    | .selfValue => some .state
    | .unary .not _ => some .bool
    | .unary .neg _ => some .int
    | .binary op a b =>
      let ta := tyOf ctx n te a
      let tb := tyOf ctx n te b
      let natural := fun (e : Expr) (t : Option VTy) =>
        t == some .nat || (match e with | .mk (.int z) _ => decide (0 ≤ z) | _ => false)
      match op with
      | .add | .mul | .div | .rem =>
        if (ta == some .nat || tb == some .nat) && natural a ta && natural b tb then some .nat
        else some .int
      | .sub =>
        if (ta.map VTy.intLike).getD false || (tb.map VTy.intLike).getD false then some .int
        else match ta, tb with
          | some (.set x), some (.set y) => if x = y then some (.set x) else none
          | _, _ => none
      | .and | .or | .implies | .eq | .ne | .lt | .le | .gt | .ge | .in_ => some .bool
      | .union | .intersect => match ta, tb with
        | some (.set x), some (.set y) => if x = y then some (.set x) else none
        | _, _ => none
      | .concat => match ta, tb with
        | some (.seq x), some (.seq y) => if x = y then some (.seq x) else none
        | _, _ => none
      | _ => none
    | .if_ _ (.mk ss t _) (some o) =>
      if needsContext n t then none else
      let tt := blockTy ss t
      match tt with
      | some t' =>
        if !t'.intLike then tt else
        let to := tyOf ctx n te o
        if to == tt then tt else if (to.map VTy.intLike).getD false then some .int else none
      | none => none
    | .block (.mk ss t _) => blockTy ss t
    | .field b f => match tyOf ctx n te b with
      | some .state => (stateField? ctx f.text).bind (ofType ctx ·.ty)
      | _ => none
    | .index b _ => match tyOf ctx n te b with
      | some (.map _ v) => some v
      | some (.seq t) => some t
      | _ => none
    | .method r m args =>
      if isSelf r then (method? ctx .fn m.text).bind (ofType ctx ·.ret)
      else match tyOf ctx n te r with
        | some (.handler i) => do
          let f ← handlerOp? ctx i m.text
          let hc ← handlerCtx ctx i
          (ofType hc f.ret).map (·.lift i)
        | _ => match m.text, args.length with
          | "len", 0 => some .int
          | "update", 2 => tyOf ctx n te r
          | _, _ => none
    | .call (.mk (.path ⟨segs, _⟩) _) _ =>
      match ctorCall? ctx segs, segs with
      | some (t, _, _), _ => some (.variant t)
      | none, [f] => (function? ctx f.text).bind (ofType ctx ·.ret)
      | none, [i, op] => do
        let f ← handlerOp? ctx i.text op.text
        let hc ← handlerCtx ctx i.text
        (ofType hc f.ret).map (·.lift i.text)
      | none, _ => none
    | .tuple [a, b] => do pure (.pair (← tyOf ctx n te a) (← tyOf ctx n te b))
    | .struct _ _ _ _ => some .state
    | .quant _ _ _ => some .bool
    | .mapOf _ v [b] =>
      match binderParts b with
      | (some y, d) => do
        let kt ← domainTyWith ctx (tyOf ctx n te) d
        let vt ← tyOf ctx n ((y, some kt) :: te) v
        pure (.map kt vt)
      | _ =>
        match pairBinder b with
        | some (x, y, d) => do
          let kt ← domainTyWith ctx (tyOf ctx n te) d
          let (ta, tb) := VTy.parts (some kt)
          let vt ← tyOf ctx n ((y, tb) :: (x, ta) :: te) v
          pure (.map kt vt)
        | none => none
    | .set xs => match xs.map (tyOf ctx n te) with
      | some t :: ts => if ts.all (· == some t) then some (.set t) else none
      | _ => none
    | .seq xs => match xs.map (tyOf ctx n te) with
      | some t :: ts => if ts.all (· == some t) then some (.seq t) else none
      | _ => none
    | _ => none

/-- Whether the outermost construct is in the fragment, decided from the source, the
static types and the environment alone, never from an operand's value. It is a whitelist:
anything not named here is a gap. A method on `self` is a state helper and a method on
anything else is a built-in, chosen by the receiver's static type. -/
def support (ctx : Ctx) (env : Env) (n : Nat) : Expr → Option Gap
  | .mk k s =>
    let ty := tyOf ctx n env.tys
    let no := fun (r : String) => some (Gap.construct r s)
    match k with
    | .bool _ | .selfValue | .set _ | .seq _ | .unary _ _ | .block _ => none
    | .tuple [_, _] => none
    | .int z => if inRange z then none else no "literal"
    | .path ⟨[_], _⟩ | .path ⟨[_, _], _⟩ => none
    | .binary op a b =>
      match op with
      | .and | .or | .implies | .eq | .ne | .add | .mul | .div | .rem | .lt | .le | .gt | .ge => none
      | .sub =>
        if ((ty a).map VTy.intLike).getD false || ((ty b).map VTy.intLike).getD false then none
        else no "set difference"
      | .union => match ty a, ty b with
        | some (.set _), some (.set _) => none
        | _, _ => no "union"
      | .in_ => match ty b with
        | some (.set _) => none
        | _ => no "membership"
      | .intersect => no "set intersection"
      | .concat => match ty a, ty b with
        | some (.seq _), some (.seq _) => none
        | _, _ => no "concatenation"
      | _ => no "operator"
    | .if_ _ _ (some _) => none
    | .field b f => match ty b with
      | some .state => if (stateField? ctx f.text).isSome then none else no "field read"
      | _ => no "field read"
    | .index b _ => match ty b with
      | some (.map _ _) | some (.seq _) => none
      | _ => no "index"
    | .struct p _ fs base => (recordIssue ctx.frame.state p fs base).bind no
    | .method r m args =>
      if isSelf r then (if (method? ctx .fn m.text).isSome then none else no "method")
      else match ty r with
      | some (.handler i) =>
        match handlerOp? ctx i m.text with
        | some f => if f.selfParam.isSome ∧ f.params.length = args.length then none else no "operation"
        | none => no "operation"
      | _ =>
      match m.text, args.length, ty r with
        | "len", 0, some (.map _ _) | "len", 0, some (.set _) | "len", 0, some (.seq _) => none
        | "update", 2, some (.map _ _) => none
        | _, _, _ => no "method"
    | .call (.mk (.path ⟨segs, _⟩) _) args =>
      match segs, ctorCall? ctx segs with
      | _, some (_, _, tys) =>
        if tys.length = args.length then none else no "constructor arguments"
      | [f], none => if (function? ctx f.text).isSome then none else no "call"
      | [i, op], none =>
        match handlerOp? ctx i.text op.text with
        | some f => if f.selfParam.isNone ∧ f.params.length = args.length then none else no "call"
        | none => no "call"
      | _, none => no "call"
    | .quant q _ _ => if q == .all || q == .exists_ then none else no "quantifier"
    | .mapOf (.mk (.path ⟨[x], _⟩) _) _ [b] =>
      match binderParts b with
      | (some y, _) => if x.text = y then none else no "table key"
      | _ => no "table binder"
    | .mapOf (.mk (.tuple [.mk (.path ⟨[x], _⟩) _, .mk (.path ⟨[y], _⟩) _]) _) _ [b] =>
      match pairBinder b with
      | some (a, c, _) => if x.text = a ∧ y.text = c then none else no "table key"
      | none => no "table binder"
    | _ => no "expression"

/-- The constructors `eval` has an arm for, written out by hand to match its arms;
everything else reaches its final gap. -/
def handled : Expr → Bool
  | .mk k _ =>
    match k with
    | .bool _ | .int _ | .selfValue | .set _ | .seq _ | .unary _ _ | .block _ => true
    | .tuple [_, _] => true
    | .path ⟨[_], _⟩ | .path ⟨[_, _], _⟩ => true
    | .binary op _ _ =>
      match op with
      | .and | .or | .implies | .eq | .ne | .union | .in_ | .add | .sub | .mul | .div | .rem
      | .concat
      | .lt | .le | .gt | .ge => true
      | _ => false
    | .if_ _ _ (some _) | .field _ _ | .index _ _ | .struct _ _ _ _ | .method _ _ _ => true
    | .call (.mk (.path _) _) _ | .quant _ _ _ => true
    | .mapOf (.mk (.path ⟨[_], _⟩) _) _ [_] => true
    | .mapOf (.mk (.tuple [.mk (.path ⟨[_], _⟩) _, .mk (.path ⟨[_], _⟩) _]) _) _ [_] => true
    | _ => false

/-- `support` admits only constructors on the `handled` list, by cases over every expression
constructor. `handled` is kept beside `eval`'s arms by hand: this theorem does not inspect
`eval`, so the list and the arms must agree on review. -/
theorem support_covers {ctx : Ctx} {env : Env} {n : Nat} {e : Expr}
    (h : support ctx env n e = none) : handled e = true := by
  rcases e with ⟨k, s⟩
  cases k <;> simp only [support] at h <;> simp only [handled] <;> (try split at h) <;> simp_all

mutual
def eval : Nat → Ctx → Env → Expr → Res Val
  | 0, _, _, _ => .gap .fuel
  | n + 1, ctx, env, e@(.mk k s) =>
    let ev := eval n ctx
    let domTy := fun (env : Env) (d : Domain) => domainTyWith ctx (tyOf ctx n env.tys) d
    match support ctx env n e with
    | some g => .gap g
    | none =>
    match k with
    | .bool b => .ok (.bool b)
    | .int z => .ok (.int z)
    | .path ⟨[x], _⟩ => resolveName ctx env x.text
    | .path ⟨[t, c], _⟩ => qualified ctx t.text c.text
    | .selfValue => match env.self with | some v => .ok v | none => .gap (.name "self")
    | .set xs => do
      let vs ← mapM' (ev env) xs
      match canon vs with
      | some c => pure (.set (.ofList c))
      | none => .gap (.construct "set element" s)
    | .seq xs => do pure (.seq (.ofList (← mapM' (ev env) xs)))
    | .tuple [a, b] => do pure (pairVal (← ev env a) (← ev env b))
    | .unary .not a => do
      let b ← boolOf (ev env a)
      pure (.bool (!b))
    | .unary .neg a => do neg (← intOf (← ev env a))
    | .binary .and a b => do
      if ← boolOf (ev env a) then pure (.bool (← boolOf (ev env b))) else pure (.bool false)
    | .binary .or a b => do
      if ← boolOf (ev env a) then pure (.bool true) else pure (.bool (← boolOf (ev env b)))
    | .binary .implies a b => do
      if ← boolOf (ev env a) then pure (.bool (← boolOf (ev env b))) else pure (.bool true)
    | .binary .eq a b => do
      let x ← ev env a
      let y ← ev env b
      pure (.bool (decide (x = y)))
    | .binary .ne a b => do
      let x ← ev env a
      let y ← ev env b
      pure (.bool (decide (x ≠ y)))
    | .binary .union a b => do
      let x ← ev env a
      let y ← ev env b
      match x, y with
      | .set xs, .set ys => match canon (xs.toList ++ ys.toList) with
        | some c => pure (.set (.ofList c))
        | none => .gap (.construct "set element" s)
      | _, _ => .gap (.construct "union" s)
    | .binary .in_ a b => do
      let x ← ev env a
      match ← ev env b with
      | .set xs => pure (.bool (decide (x ∈ xs.toList)))
      | _ => .gap (.construct "membership" s)
    | .binary .concat a b => do
      match ← ev env a, ← ev env b with
      | .seq xs, .seq ys => pure (.seq (.ofList (xs.toList ++ ys.toList)))
      | _, _ => .gap (.construct "concatenation" s)
    | .binary op a b => do
      let x ← intOf (← ev env a)
      let y ← intOf (← ev env b)
      arith op x y s
    | .if_ c t (some o) => do
      if ← boolOf (ev env c) then evalBlock n ctx env t else ev env o
    | .block b => evalBlock n ctx env b
    | .field b f => do
      match ← ev env b with
      | .record _ ns vs => match field f.text ns vs.toList with
        | some v => pure v
        | none => .gap (.name f.text)
      | _ => .gap (.construct "field read" s)
    | .index b i => do
      let c ← ev env b
      let k ← ev env i
      match c, k with
      | .map ks vs, _ => match lookup k ks.toList vs.toList with
        | some v => pure v
        | none => .gap (.construct "table key" s)
      | .seq xs, .int z =>
        if 0 ≤ z then
          match xs.toList[z.toNat]? with | some v => pure v | none => .fault
        else .fault
      | _, _ => .gap (.construct "index" s)
    | .struct _ _ fs base => do
      let st := ctx.frame.state
      let written ← mapM' (fun (x, e) => do
          match e with
          | some e => pure (x.text, ← ev env e)
          | none => pure (x.text, ← resolveName ctx env x.text)) fs
      let b ← match base with
        | some e => do pure (some (← ev env e))
        | none => pure none
      let vs ← assemble ctx st.fields written b s
      pure (.record st.name.text (st.fields.map (·.name.text)) (.ofList vs))
    | .method r m args => do
      let recv ← ev env r
      let vs ← mapM' (fun a => ev env (argValue a)) args
      if isSelf r then
        match method? ctx .fn m.text with
        | some f => do
          let e ← bindParams ctx ⟨[], some recv, []⟩ f.params vs
          narrow ctx f.ret (← evalBlock n ctx e f.body)
        | none => .gap (.construct "method" s)
      else
      match tyOf ctx n env.tys r with
      | some (.handler i) =>
        match handlerOp? ctx i m.text, handlerCtx ctx i with
        | some f, some hc => do
          let e ← bindParams hc ⟨[], some recv, []⟩ f.params vs
          narrow hc f.ret (← evalBlock n hc e f.body)
        | _, _ => .gap (.construct "operation" s)
      | _ =>
      match m.text, recv, vs, tyOf ctx n env.tys r with
      | "len", .set xs, [], _ => pure (.int xs.toList.length)
      | "len", .map ks _, [], _ => pure (.int ks.toList.length)
      | "len", .seq xs, [], _ => pure (.int xs.toList.length)
      | "update", .map ks ws, [k, v], some (.map _ vt) => do
        -- The value crosses the boundary of the receiver's static value type.
        let v ← narrowV ctx vt v
        match replace k v ks.toList ws.toList with
        | some ws' => pure (.map ks (.ofList ws'))
        | none => .gap (.construct "table key" s)
      | _, _, _, _ => .gap (.construct "method receiver" s)
    | .call (.mk (.path ⟨segs, _⟩) _) args => do
      match segs, ctorCall? ctx segs with
      | _, some (t, i, tys) => do
        let vs ← mapM' (fun a => ev env (argValue a)) args
        let vs ← mapM' (fun (ty, v) => narrow ctx ty v) (tys.zip vs)
        pure (.ctor t i (.ofList vs))
      | [f], none =>
        match function? ctx f.text with
        | some fn => do
          let vs ← mapM' (fun a => ev env (argValue a)) args
          let e ← bindParams ctx ⟨[], none, []⟩ fn.params vs
          narrow ctx fn.ret (← evalBlock n ctx e fn.body)
        | none => .gap (.construct "call" s)
      | [i, op], none =>
        match handlerOp? ctx i.text op.text, handlerCtx ctx i.text with
        | some f, some hc => do
          let vs ← mapM' (fun a => ev env (argValue a)) args
          let e ← bindParams hc ⟨[], none, []⟩ f.params vs
          narrow hc f.ret (← evalBlock n hc e f.body)
        | _, _ => .gap (.construct "call" s)
      | _, none => .gap (.construct "call" s)
    | .quant q bs body => do
      let envs ← bindersWith (domain n ctx) domTy env bs
      match q with
      | .all => allOf (fun e => evalBlock n ctx e body) envs
      | .exists_ => anyOf (fun e => evalBlock n ctx e body) envs
      | _ => .gap (.construct "quantifier" s)
    | .mapOf _ v [b] => do
      match binderParts b with
      | (some y, d) => do
        let ks ← domain n ctx env d
        let vs ← mapM' (fun k => ev (env.bind y k (domTy env d)) v) ks
        pure (.map (.ofList ks) (.ofList vs))
      | _ =>
        match pairBinder b with
        | some (x, y, d) => do
          let ks ← domain n ctx env d
          let (ta, tb) := VTy.parts (domTy env d)
          let vs ← mapM' (fun k => match k with
              | .record "" _ ps => match ps.toList with
                | [p, q] => ev ((env.bind x p ta).bind y q tb) v
                | _ => .gap (.construct "table binder" s)
              | _ => .gap (.construct "table binder" s)) ks
          pure (.map (.ofList ks) (.ofList vs))
        | none => .gap (.construct "table binder" s)
    | _ => .gap (.construct "expression" s)

def evalBlock : Nat → Ctx → Env → Block → Res Val
  | 0, _, _, _ => .gap .fuel
  | n + 1, ctx, env, .mk ss t _ => blockWith ctx (eval n ctx) (fun env e => tyOf ctx n env.tys e) env ss t

def domain : Nat → Ctx → Env → Domain → Res (List Val)
  | 0, _, _, _ => .gap .fuel
  | _ + 1, ctx, _, .type t => typeDomain ctx t
  | n + 1, ctx, env, .in_ (.mk (.range lo hi inc) s) => do
    match ← eval n ctx env lo, ← eval n ctx env hi with
    | .int a, .int b => pure (ascending a b inc)
    | _, _ => .gap (.construct "range" s)
  | n + 1, ctx, env, .in_ e => do
    match ← eval n ctx env e with
    | .set xs => pure xs.toList
    | _ => .gap (.construct "binder domain" (exprSpan e))
end

/-- An unsupported construct is a gap whatever its operands would do. -/
theorem support_first {n : Nat} {ctx : Ctx} {env : Env} {e : Expr} {g : Gap}
    (h : support ctx env n e = some g) : eval (n + 1) ctx env e = .gap g := by
  cases e with
  | mk k s => simp only [eval, h]

/-- Candidate states of an action, in order with duplicates, and whether any enabled branch
faulted. A gap anywhere makes the whole run a gap. -/
inductive Run where
  | gap (g : Gap)
  | done (states : List Val) (fault : Bool)
  deriving DecidableEq

def Run.join : Run → Run → Run
  | .gap g, _ => .gap g
  | .done _ _, .gap g => .gap g
  | .done a f, .done b f' => .done (a ++ b) (f || f')

def Run.concat : List Run → Run
  | [] => .done [] false
  | r :: rs => r.join (Run.concat rs)

def Run.ofRes : Res Val → Run
  | .ok v => .done [v] false
  | .fault => .done [] true
  | .gap g => .gap g

/-- Statements of an action block: a false `require` disables the branch, a faulting guard
or `let` is a fault of the branch. -/
def runBlockWith (ctx : Ctx) (ev : Env → Expr → Res Val) (tyIn : Env → Expr → Option VTy)
    (rn : Env → Expr → Run) (env : Env) :
    List Stmt → Expr → Run
  | [], tail => rn env tail
  | .let_ p ty e s :: rest, tail =>
    match patternName p, ty.any isNat with
    | some x, false => match ev env e >>= fun v => match ty with | some t => narrow ctx t v | none => pure v with
      | .ok v => runBlockWith ctx ev tyIn rn (env.bind x v (letTy ctx tyIn env ty e)) rest tail
      | .fault => .done [] true
      | .gap g => .gap g
    | none, false =>
      match pairNames p, ty with
      | some xy, none =>
        match ev env e with
        | .ok v => match bindPair env xy (tyIn env e) v with
          | some env' => runBlockWith ctx ev tyIn rn env' rest tail
          | none => .gap (.construct "let pattern" s)
        | .fault => .done [] true
        | .gap g => .gap g
      | _, _ => .gap (.construct "let pattern" s)
    | _, _ => .gap (.construct "let pattern" s)
  | .require c _ :: rest, tail =>
    match boolOf (ev env c) with
    | .ok true => runBlockWith ctx ev tyIn rn env rest tail
    | .ok false => .done [] false
    | .fault => .done [] true
    | .gap g => .gap g
  | .requireLet _ _ s :: _, _ => .gap (.construct "require let" s)

def run : Nat → Ctx → Env → Expr → Run
  | 0, _, _, _ => .gap .fuel
  | n + 1, ctx, env, e@(.mk k s) =>
    let block := fun (env : Env) (b : Block) =>
      runBlockWith ctx (eval n ctx) (fun env e => tyOf ctx n env.tys e) (run n ctx) env (blockParts b).1 (blockParts b).2
    match k with
    | .block b => block env b
    | .if_ _ _ none => .gap (.construct "if without else" s)
    | .if_ c t (some o) =>
      match boolOf (eval n ctx env c) with
      | .ok true => block env t
      | .ok false => run n ctx env o
      | .fault => .done [] true
      | .gap g => .gap g
    | .any bs body =>
      match bindersWith (domain n ctx) (fun env d => domainTyWith ctx (tyOf ctx n env.tys) d) env bs with
      | .ok envs =>
        Run.concat (envs.map fun env' => match body with
          | .arms arms => Run.concat (arms.map (run n ctx env'))
          | .block b => block env' b)
      | .fault => .done [] true
      | .gap g => .gap g
    | .method r m args =>
      match (if isSelf r then method? ctx .action m.text else none) with
      | some f =>
        match (do
            let recv ← eval n ctx env r
            let vs ← mapM' (fun a => eval n ctx env (argValue a)) args
            bindParams ctx ⟨[], some recv, []⟩ f.params vs) with
        | .ok env' => block env' f.body
        | .fault => .done [] true
        | .gap g => .gap g
      | none => Run.ofRes (eval n ctx env e)
    | _ => Run.ofRes (eval n ctx env e)

end SourceSem
