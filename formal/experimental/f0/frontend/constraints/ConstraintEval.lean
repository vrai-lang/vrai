import SourceStatement

/-! Source v1.1 expressions for constrained models (experimental, unsigned).

The canonical evaluator has no rule for any corpus model that sets
`constraints`. This evaluator is asked only after the canonical one answers
with a gap, and gives the rules RFD0001 states for the constructs those models
use. Anything else is still a gap, `Nat` included.

* A `let` may take a struct apart. The stock engine refuses that, so this rule
  and ghost fields have no engine to compare with.
* Structs, positional constructors, comprehensions and sequences of any value.
* `let s = self.a(..)` branches once for each successor of the action `a`.
* A string is its characters. A float is kept only when it is an integer of
  magnitude at most 2^24, which f32 and f64 both represent, so every
  admitted sum, difference and comparison is exact. -/

namespace F0.Constrained.Eval
open Surface SourceSem

abbrev Records := List StructItem

-- `#` cannot start a type name, so these never meet a declared variant.
def char (c : Char) : Val := .ctor "#Char" c.toNat .nil
def string (s : String) : Val := .ctor "#String" 0 (.ofList (s.toList.map char))
def float (z : Int) : Val := .ctor "#float" 0 (.cons (.int z) .nil)

def exact (z : Int) (s : Span) : Res Val :=
  if z.natAbs ≤ 16777216 then .ok (float z) else .gap (.construct "inexact float" s)

/-- `digits.0`, without a suffix, sign or exponent. -/
def readFloat (s : Span) (raw : String) : Res Val :=
  let whole := raw.toList.takeWhile (· != '.')
  let rest := raw.toList.dropWhile (· != '.')
  if whole.isEmpty || !whole.all Char.isDigit || rest.length < 2 || !(rest.drop 1).all (· == '0') then
    .gap (.construct "float literal" s)
  else exact (whole.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat) s

private def nats (a b : Nat) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- The first difference of two maps, given that of each key and each value. -/
def entries : List Ordering → List Ordering → Ordering
  | .eq::os, .eq::ps => entries os ps
  | .eq::_, p::_ => p
  | o::_, _ => o
  | [], _ => .eq

mutual
/-- The engine's order on the values of one type (`spock_engine/src/order.rs`),
equal to `SourceSem.before` on scalars. A shorter set, sequence or map comes
first, and maps of one size compare entry by entry. A quantifier stops at the
first witness, so this order decides whether it meets a fault. -/
def order : Val → Val → Option Ordering
  | .bool a, .bool b => some (nats a.toNat b.toNat)
  | .int a, .int b => some (if a < b then .lt else if a = b then .eq else .gt)
  | .atom d i, .atom e j => if d = e then some (nats i j) else none
  | .ctor t i xs, .ctor u j ys =>
    if t = u then match nats i j with
      | .eq => orders xs ys
      | o => some o
    else none
  | .set xs, .set ys | .seq xs, .seq ys =>
    match nats xs.toList.length ys.toList.length with
    | .eq => orders xs ys
    | o => some o
  | .map ks xs, .map ls ys =>
    match nats ks.toList.length ls.toList.length with
    | .eq => match each ks ls, each xs ys with
      | some os, some ps => some (entries os ps)
      | _, _ => none
    | o => some o
  | .record t _ xs, .record u _ ys => if t = u then orders xs ys else none
  | _, _ => none
def orders : Vals → Vals → Option Ordering
  | .nil, .nil => some .eq
  | .nil, .cons .. => some .lt
  | .cons .., .nil => some .gt
  | .cons x xs, .cons y ys => match order x y with
    | some .eq => orders xs ys
    | o => o
def each : Vals → Vals → Option (List Ordering)
  | .nil, .nil => some []
  | .cons x xs, .cons y ys => match order x y, each xs ys with
    | some o, some os => some (o::os)
    | _, _ => none
  | _, _ => none
end

def insert (v : Val) : List Val → Option (List Val)
  | [] => some [v]
  | w :: ws => match order v w with
    | some .lt => some (v :: w :: ws)
    | some .eq => some (w :: ws)
    | some .gt => (insert v ws).map (w :: ·)
    | none => none

def canon : List Val → Option (List Val)
  | [] => some []
  | v :: vs => (canon vs).bind (insert v)

def setOf (vs : List Val) (s : Span) : Res Val :=
  match canon vs with
  | some xs => .ok (.set (.ofList xs))
  | none => .gap (.construct "set element" s)

def every {α} (f : α → Res Bool) : List α → Res Bool
  | [] => .ok true
  | x :: xs => do
    let a ← f x
    let b ← every f xs
    return a && b

/-- Whether a type holds a range at any depth, so that slot 0 exists. Only the
types listed here have rules. `Nat` and every other one is a gap, wherever it is
nested. The engine converts to `Nat` when it stores an element, and nothing here
does. -/
def bounded (ctx : Ctx) (ds : Records) : Nat → TypeExpr → Res Bool
  | 0, _ => .gap .fuel
  | _+1, .mk (.range lo hi inc) _ => do let _ ← boundOf lo hi inc; return true
  | n+1, .mk (.path p args) s => do
    let unknown : Res (List TypeExpr) := .gap (.construct "declared type" s)
    let inner ← match p.segments.map (·.text), args with
      | [x], [] => match F0.Loading.recordAt ds ctx.frame.state.name.text p,
          Ident.lookup x ctx.frame.ctors, Ident.lookup x ctx.frame.domains,
          Ident.lookup x ctx.frame.aliases with
        | some st, _, _, _ => pure (st.fields.map (·.ty))
        | none, some cs, _, _ => pure (cs.flatMap fun c => match c.payload with
          | .none => []
          | .positional ts => ts
          | .named fs => fs.map (·.ty))
        | none, none, some _, _ => pure []
        | none, none, none, some t => pure [t]
        | none, none, none, none =>
          if ["Bool","Int","Char","String","f32","f64"].contains x then pure [] else unknown
      | ["Set"], [t] | ["Seq"], [t] => pure [t]
      | ["Map"], [k,t] => pure [k,t]
      | _, _ => unknown
    return (← mapM' (bounded ctx ds n) inner).any id
  | _+1, .mk _ s => .gap (.construct "declared type" s)

/-- Check the whole shape of a value. False means only that some integer is
outside its range. Unlike a shape error this is a fact about a state. -/
def shape (ctx : Ctx) (ds : Records) : Nat → TypeExpr → Val → Res Bool
  | 0, _, _ => .gap .fuel
  | _+1, .mk (.range lo hi inc) _, v => do
    let (a,b) ← boundOf lo hi inc
    let .int z := v | .gap (.frame "value shape")
    return decide (a ≤ z) && decide (z ≤ b)
  | n+1, .mk (.path p args) s, v =>
    match p.segments.map (·.text), args with
    | [x], [] =>
      match F0.Loading.recordAt ds ctx.frame.state.name.text p with
      | some st => match v with
        | .record name ns vs =>
          if name == st.name.text && ns == st.fields.map (·.name.text) &&
              vs.toList.length == ns.length then
            every (fun (d,w) => shape ctx ds n d.ty w) (st.fields.zip vs.toList)
          else .gap (.frame "record identity")
        | _ => .gap (.frame "value shape")
      | none =>
        match Ident.lookup x ctx.frame.ctors, Ident.lookup x ctx.frame.domains,
            Ident.lookup x ctx.frame.aliases with
        | some _, _, _ => match v with
          | .ctor t i vs =>
            if t ≠ x then .gap (.frame "value shape") else
            match ctorDecl? ctx t i, vs.toList with
            | some ⟨_,.none,_⟩, [] => .ok true
            | some ⟨_,.positional ts,_⟩, ws =>
              if ts.length ≠ ws.length then .gap (.frame "payload arity") else
              every (fun (t,w) => shape ctx ds n t w) (ts.zip ws)
            | _, _ => .gap (.frame "payload")
          | _ => .gap (.frame "value shape")
        | none, some ls, _ => match v with
          | .atom d i => if d = x ∧ i < ls.length then .ok true else .gap (.frame "value shape")
          | _ => .gap (.frame "value shape")
        | none, none, some t => shape ctx ds n t v
        | none, none, none => match x, v with
          | "Bool", .bool _ | "Int", .int _ => .ok true
          | "Char", .ctor "#Char" _ .nil => .ok true
          | "String", .ctor "#String" 0 _ => .ok true
          | "f32", .ctor "#float" 0 _ | "f64", .ctor "#float" 0 _ => .ok true
          | _, _ => .gap (.construct "declared type" s)
    | ["Set"], [t] => match v with
      | .set xs => every (shape ctx ds n t) xs.toList
      | _ => .gap (.frame "value shape")
    | ["Seq"], [t] => match v with
      | .seq xs => every (shape ctx ds n t) xs.toList
      | _ => .gap (.frame "value shape")
    | ["Map"], [k,t] => match v with
      | .map ks xs => do
        let a ← every (shape ctx ds n k) ks.toList
        let b ← every (shape ctx ds n t) xs.toList
        return a && b
      | _ => .gap (.frame "value shape")
    | _, _ => .gap (.construct "declared type" s)
  | _, .mk _ s, _ => .gap (.construct "declared type" s)

/-- The type must be supported all the way down before its value is looked at.
An empty collection would otherwise say nothing about its elements. -/
def conform (ctx : Ctx) (ds : Records) (n : Nat) (t : TypeExpr) (v : Val) : Res Bool := do
  let _ ← bounded ctx ds n t
  shape ctx ds n t v

def typeDepth := 32

/-- The engine checks ranges on the states it finds, not inside a step. -/
def cross (ctx : Ctx) (ds : Records) (t : TypeExpr) (v : Val) : Res Val := do
  let _ ← conform ctx ds typeDepth t v
  return v

def record (ctx : Ctx) (ds : Records) (env : Env) (ev : Expr → Res Val)
    (p : Path) (fs : List (Ident × Option Expr)) (base : Option Expr) (s : Span) : Res Val := do
  let some st := F0.Loading.recordAt ds ctx.frame.state.name.text p | .gap (.construct "record type" s)
  if let some why := recordIssue st p fs base then .gap (.construct why s)
  let written ← mapM' (fun (id,e) => do
    let w ← match e with
      | some e => ev e
      | none => resolveName ctx env id.text
    return (id.text,w)) fs
  let spread ← match base with
    | none => pure []
    | some e => do
      let .record name ns vs ← ev e | .gap (.construct "spread" s)
      unless name == st.name.text do .gap (.construct "spread" s)
      pure (ns.zip vs.toList)
  let values ← mapM' (fun d => do
    let some w := Ident.lookup d.name.text (written ++ spread) | .gap (.name d.name.text)
    cross ctx ds d.ty w) st.fields
  return .record st.name.text (st.fields.map (·.name.text)) (.ofList values)

/-- Destructuring a ghost field `#x` binds `x`. -/
def bare (x : String) : String :=
  match x.toList with
  | '#' :: cs => String.ofList cs
  | _ => x

def bindLet (ctx : Ctx) (ds : Records) (env : Env) (p : Pattern) (ty : Option TypeExpr)
    (v : Val) (s : Span) : Res Env := do
  let v ← match ty with
    | some t => cross ctx ds t v
    | none => pure v
  if let some x := patternName p then return env.bind x v none
  let .mk (.named q fs rest) _ := p | .gap (.construct "let pattern" s)
  let some st := F0.Loading.recordAt ds ctx.frame.state.name.text q | .gap (.construct "pattern type" s)
  let .record name ns vs := v | .gap (.construct "record pattern" s)
  let xs := fs.map (·.1.text)
  unless name == st.name.text && fs.all (·.2.isNone) && decide xs.Nodup &&
      (rest || xs.length == ns.length) do .gap (.construct "record pattern" s)
  let pairs ← mapM' (fun x => do
    let some w := field x ns vs.toList | .gap (.name x)
    return (bare x,w)) xs
  return pairs.foldl (fun e (x,w) => e.bind x w none) env

def binderEnvs (ctx : Ctx) (ev : Env → Expr → Res Val) : Env → List Binder → Res (List Env) :=
  bindersWith (fun env d => match d with
    | .type t => typeDomain ctx t
    | .in_ (.mk (.range lo hi inc) s) => do
      let .int a ← ev env lo | .gap (.construct "range" s)
      let .int b ← ev env hi | .gap (.construct "range" s)
      return ascending a b inc
    | .in_ e => do
      let .set xs ← ev env e | .gap (.construct "binder domain" (exprSpan e))
      return xs.toList) (fun _ _ => none)

def pureBlock (ctx : Ctx) (ds : Records) (ev : Env → Expr → Res Val) (env : Env) :
    List Stmt → Expr → Res Val
  | [], t => ev env t
  | .let_ p ty e s :: ss, t => do pureBlock ctx ds ev (← bindLet ctx ds env p ty (← ev env e) s) ss t
  | .require _ s :: _, _ => .gap (.construct "require in a pure block" s)
  | .requireLet _ _ s :: _, _ => .gap (.construct "require let" s)

def bindArgs (ctx : Ctx) (ds : Records) (env : Env) : List Param → List Val → Res Env
  | [], [] => .ok env
  | .mk x t _ :: ps, v :: vs => do
    bindArgs ctx ds (env.bind x.text (← cross ctx ds t v) none) ps vs
  | _, _ => .gap (.frame "argument count")

def least (min : Bool) : List Val → Res Int
  | [] => .fault
  | [v] => intOf v
  | v :: vs => do
    let a ← intOf v
    let b ← least min vs
    return if (if min then decide (a ≤ b) else decide (b ≤ a)) then a else b

/-- Built-in methods, chosen by the receiver as in the Rust lowering. -/
def builtin (recv : Val) (m : String) (args : List Val) (s : Span) : Res Val :=
  match recv, m, args with
  | .set xs, "len", [] | .seq xs, "len", [] | .map xs _, "len", []
  | .ctor "#String" 0 xs, "len", [] => .ok (.int xs.toList.length)
  | .set xs, "is_empty", [] | .seq xs, "is_empty", [] | .map xs _, "is_empty", []
  | .ctor "#String" 0 xs, "is_empty", [] => .ok (.bool xs.toList.isEmpty)
  | .ctor "#String" 0 xs, "chars", [] => .ok (.seq xs)
  | .set xs, "min", [] => do return .int (← least true xs.toList)
  | .set xs, "max", [] => do return .int (← least false xs.toList)
  | .seq xs, "push", [v] => .ok (.seq (.ofList (xs.toList ++ [v])))
  | .seq xs, "head", [] => match xs with
    | .cons v _ => .ok v
    | .nil => .fault
  | .seq xs, "tail", [] => match xs with
    | .cons _ vs => .ok (.seq vs)
    | .nil => .fault
  | .seq xs, "slice", [.int i,.int j] =>
    if 0 ≤ i ∧ i ≤ j ∧ j ≤ xs.toList.length then
      .ok (.seq (.ofList ((xs.toList.drop i.toNat).take (j-i).toNat)))
    else .fault
  | .seq xs, "elements", [] => setOf xs.toList s
  | .map ks ws, "update", [k,v] => match replace k v ks.toList ws.toList with
    | some ys => .ok (.map ks (.ofList ys))
    | none => .gap (.construct "table key" s)
  | _, _, _ => .gap (.construct "method" s)

def binary (op : BinaryOp) (x y : Val) (s : Span) : Res Val :=
  match op, x, y with
  | .eq, _, _ => .ok (.bool (decide (x = y)))
  | .ne, _, _ => .ok (.bool (decide (x ≠ y)))
  | .union, .set xs, .set ys => setOf (xs.toList ++ ys.toList) s
  | .intersect, .set xs, .set ys =>
    .ok (.set (.ofList (xs.toList.filter fun v => decide (v ∈ ys.toList))))
  | .sub, .set xs, .set ys =>
    .ok (.set (.ofList (xs.toList.filter fun v => !decide (v ∈ ys.toList))))
  | .in_, _, .set ys => .ok (.bool (decide (x ∈ ys.toList)))
  | _, .int a, .int b => arith op a b s
  | _, .ctor "#float" 0 (.cons (.int a) .nil), .ctor "#float" 0 (.cons (.int b) .nil) =>
    match op with
    | .add => exact (a+b) s
    | .sub => exact (a-b) s
    | .lt | .le | .gt | .ge => arith op a b s
    | _ => .gap (.construct "float operator" s)
  | _, _, _ => .gap (.construct "operator" s)

/-- A method on a value of the state type, of the given kind. -/
def stateMethod (ctx : Ctx) (kind : FnKind) (recv : Val) (m : String) : Option FnItem :=
  match recv with
  | .record name _ _ => if name == ctx.frame.state.name.text then method? ctx kind m else none
  | _ => none

def value (ctx : Ctx) (ds : Records) : Nat → Env → Expr → Res Val
  | 0, _, _ => .gap .fuel
  | n+1, env, .mk k s =>
    let ev := value ctx ds n env
    let block := fun (en : Env) (b : Block) =>
      pureBlock ctx ds (value ctx ds n) en (blockParts b).1 (blockParts b).2
    let plain := fun (args : List Arg) => do
      unless args.all (fun | .mk label _ => label.isNone) do .gap (.construct "argument label" s)
      mapM' (fun a => ev (argValue a)) args
    match k with
    | .bool b => .ok (.bool b)
    | .int z => if inRange z then .ok (.int z) else .gap (.construct "literal" s)
    | .strLit x => .ok (string x)
    | .charLit c => .ok (char c)
    | .floatLit raw => readFloat s raw
    | .path ⟨[x],_⟩ => resolveName ctx env x.text
    | .path ⟨[t,c],_⟩ => qualified ctx t.text c.text
    | .selfValue => match env.self with
      | some v => .ok v
      | none => .gap (.name "self")
    | .set xs => do setOf (← mapM' ev xs) s
    | .seq xs => do return .seq (.ofList (← mapM' ev xs))
    | .setOf e bs cond => do
      let envs ← binderEnvs ctx (value ctx ds n) env bs
      let vs ← mapM' (fun en => do
        let keep ← match cond with
          | none => pure true
          | some c => boolOf (value ctx ds n en c)
        if keep then pure [← value ctx ds n en e] else pure []) envs
      setOf vs.flatten s
    | .mapOf (.mk (.path ⟨[x],_⟩) _) e [b] => do
      let envs ← binderEnvs ctx (value ctx ds n) env [b]
      unless (binderParts b).1 == some x.text do .gap (.construct "table key" s)
      let ks ← mapM' (fun (en : Env) => resolveName ctx en x.text) envs
      let vs ← mapM' (fun en => value ctx ds n en e) envs
      return .map (.ofList ks) (.ofList vs)
    | .unary .not a => do return .bool (!(← boolOf (ev a)))
    | .unary .neg a => do neg (← intOf (← ev a))
    | .binary .and a b => do
      if ← boolOf (ev a) then return .bool (← boolOf (ev b)) else return .bool false
    | .binary .or a b => do
      if ← boolOf (ev a) then return .bool true else return .bool (← boolOf (ev b))
    | .binary .implies a b => do
      if ← boolOf (ev a) then return .bool (← boolOf (ev b)) else return .bool true
    | .binary op a b => do binary op (← ev a) (← ev b) s
    | .if_ c t (some o) => do if ← boolOf (ev c) then block env t else ev o
    | .block b => block env b
    | .field b f => do
      let .record _ ns vs ← ev b | .gap (.construct "field read" s)
      let some v := field f.text ns vs.toList | .gap (.name f.text)
      return v
    | .index b i => do
      match ← ev b, ← ev i with
      | .map ks vs, x => match lookup x ks.toList vs.toList with
        | some v => return v
        | none => .gap (.construct "table key" s)
      | .seq xs, .int z =>
        if 0 ≤ z then match xs.toList[z.toNat]? with
          | some v => return v
          | none => .fault
        else .fault
      | _, _ => .gap (.construct "index" s)
    | .struct p [] fs base => record ctx ds env ev p fs base s
    | .method r m args => do
      let recv ← ev r
      let vs ← plain args
      match stateMethod ctx .fn recv m.text with
      | some f => cross ctx ds f.ret (← block (← bindArgs ctx ds ⟨[],some recv,[]⟩ f.params vs) f.body)
      | none => builtin recv m.text vs s
    | .call (.mk (.path ⟨segs,_⟩) _) args => do
      let vs ← plain args
      match ctorCall? ctx segs, segs with
      | some (t,i,ts), _ =>
        unless ts.length == vs.length do .gap (.construct "constructor arguments" s)
        return .ctor t i (.ofList (← mapM' (fun (t,v) => cross ctx ds t v) (ts.zip vs)))
      | none, [id] =>
        let some f := function? ctx id.text | .gap (.construct "call" s)
        cross ctx ds f.ret (← block (← bindArgs ctx ds ⟨[],none,[]⟩ f.params vs) f.body)
      | _, _ => .gap (.construct "call" s)
    | .quant q bs body => do
      let envs ← binderEnvs ctx (value ctx ds n) env bs
      match q with
      | .all => allOf (fun en => block en body) envs
      | .exists_ => anyOf (fun en => block en body) envs
      | _ => .gap (.construct "quantifier" s)
    | _ => .gap (.construct "expression" s)

/-- The step an expression takes when it calls an action on a state, with the
type it returns. -/
def actionCall (ctx : Ctx) (ds : Records) (ev : Expr → Res Val) (e : Expr) :
    Option (Res (Env × Block × TypeExpr)) :=
  match e with
  | .mk (.method r m args) s =>
    if (method? ctx .action m.text).isNone then none else some (do
      let recv ← ev r
      let some f := stateMethod ctx .action recv m.text | .gap (.construct "action receiver" s)
      unless args.all (fun | .mk label _ => label.isNone) do .gap (.construct "argument label" s)
      let vs ← mapM' (fun a => ev (argValue a)) args
      return (← bindArgs ctx ds ⟨[],some recv,[]⟩ f.params vs, f.body, f.ret))
  | _ => none

/-- Every branch after a bound action, keeping a fault beside its successors. -/
def andThen (r : Run) (f : Val → Run) : Run :=
  match r with
  | .gap g => .gap g
  | .done vs fault => (Run.concat (vs.map f)).join (.done [] fault)

def lift {α} (r : Res α) (f : α → Run) : Run :=
  match r with
  | .ok a => f a
  | .fault => .done [] true
  | .gap g => .gap g

/-- Results of a declared type. The type is checked even if there are none. -/
def results (ctx : Ctx) (ds : Records) (t : TypeExpr) (r : Run) : Run :=
  lift (bounded ctx ds typeDepth t) fun _ => andThen r fun v => Run.ofRes (cross ctx ds t v)

def actionBlock (ctx : Ctx) (ds : Records) (ev : Env → Expr → Res Val) (rn : Env → Expr → Run)
    (env : Env) : List Stmt → Expr → Run
  | [], t => rn env t
  | .require c _ :: ss, t => lift (boolOf (ev env c)) fun b =>
      if b then actionBlock ctx ds ev rn env ss t else .done [] false
  | .let_ p ty e s :: ss, t =>
    let next := fun v => lift (bindLet ctx ds env p ty v s) fun en => actionBlock ctx ds ev rn en ss t
    if (actionCall ctx ds (ev env) e).isSome then andThen (rn env e) next else lift (ev env e) next
  | .requireLet _ _ s :: _, _ => .gap (.construct "require let" s)

def action (ctx : Ctx) (ds : Records) : Nat → Env → Expr → Run
  | 0, _, _ => .gap .fuel
  | n+1, env, e@(.mk k s) =>
    let block := fun (en : Env) (b : Block) =>
      actionBlock ctx ds (value ctx ds n) (action ctx ds n) en (blockParts b).1 (blockParts b).2
    match k with
    | .block b => block env b
    | .if_ _ _ none => .gap (.construct "if without else" s)
    | .if_ c t (some o) => lift (boolOf (value ctx ds n env c)) fun b =>
        if b then block env t else action ctx ds n env o
    | .any bs body => lift (binderEnvs ctx (value ctx ds n) env bs) fun envs =>
        Run.concat (envs.map fun en => match body with
          | .arms arms => Run.concat (arms.map (action ctx ds n en))
          | .block b => block en b)
    | _ => match actionCall ctx ds (value ctx ds n env) e with
      | some r => lift r fun (en,b,t) => results ctx ds t (block en b)
      | none => Run.ofRes (value ctx ds n env e)

/-- The whole of `init`, or of `next` on a state. -/
def body (ctx : Ctx) (ds : Records) (self : Option Val) (f : FnItem) : Run :=
  results ctx ds f.ret (action ctx ds budget ⟨[],self,[]⟩ (.mk (.block f.body) (blockSpan f.body)))

/-- The type of a state, all of its fields included. -/
def stateType (ctx : Ctx) : TypeExpr :=
  let st := ctx.frame.state
  .mk (.path ⟨[st.name],st.span⟩ []) st.span

/-- Slot 0 when some field states a range, then every requested invariant. The
shape of the whole state is checked even when no field states one. -/
def slots (ctx : Ctx) (ds : Records) (v : Val) : List Pred :=
  let st := ctx.frame.state
  let first := match conform ctx ds typeDepth (stateType ctx) v, mapM' (bounded ctx ds typeDepth) (st.fields.map (·.ty)) with
    | .gap g, _ | _, .gap g => [.gap g]
    | .fault, _ | _, .fault => [.gap (.frame "state type")]
    | .ok b, .ok marks => if marks.any id then [.verdict (if b then .holds else .fails)] else []
  first ++ ctx.frame.requests.map fun (_,f) =>
    predOf (value ctx ds budget ⟨[],some v,[]⟩ (.mk (.block f.body) (blockSpan f.body)))

/-- `Loading.loadPlanWith`, and init by these rules only where that reader
stops at an unsupported construct while it initializes. A start may repeat.
Only membership matters, and removing repeats is quadratic for the kernel. -/
def load (p : F0.Loading.Plan) (m : String) : Loaded :=
  match F0.Loading.loadPlanWith F0.Canonical.elaborate p m with
  | .gap (.construct why s) => Id.run do
    let refused := Loaded.gap (.construct why s)
    let .ok fr := F0.Loading.frame p m | return refused
    let .inr raw := evalConsts fr [] (constOrder fr.consts) | return refused
    let .ok resolved := F0.Loading.bounds raw | return refused
    let some ctx := F0.Canonical.elaborate resolved | return refused
    let f := ctx.frame
    if let some l := ((checkBounds (boundTypes f)).orElse
        (fun _ => checkConstBounds f ctx (constOrder f.consts))).orElse
        (fun _ => checkAssumptions ctx f.assumptions) then return l
    if F0.Loading.largeProduct ctx 256 (.mk (.block f.init.body) f.init.span) then return refused
    let .ok ds := F0.Loading.declarations p ctx | return refused
    return match body ctx ds none f.init with
      | .gap g => .gap g
      | .done _ true => .stop .initFault
      | .done [] false => .stop .emptyStart
      | .done vs false => .ready ctx vs
  | l => l

end F0.Constrained.Eval
