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
-/

namespace SourceSem
open Surface

structure Ctx where
  frame : Frame
  consts : List (String × Val)

structure Env where
  locals : List (String × Val)
  self : Option Val

def Env.bind (env : Env) (x : String) (v : Val) : Env := { env with locals := (x, v) :: env.locals }

def Ident.lookup {α} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, a) :: rest => if x = y then some a else Ident.lookup x rest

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

/-- The canonical elements of a type used as a binder domain. A literal range alias
denotes its range. -/
def typeDomain (ctx : Ctx) : TypeExpr → Res (List Val)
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

/-- Storing into a typed destination checks every `Nat` position of the type, inside
`Map`, `Set` and `Seq` too. A table whose value type is `Nat` is marked, so a later
`update` with a negative value faults. -/
def narrowAt : Nat → TypeExpr → Val → Res Val
  | 0, _, _ => .gap .fuel
  | n + 1, t, v =>
    match t, v with
    | .mk (.path ⟨[x], _⟩ []) _, .int z =>
      if x.text = "Nat" ∧ z < 0 then .fault else .ok v
    | .mk (.path ⟨[m], _⟩ [kt, vt]) _, .map _ ks vs =>
      if m.text = "Map" then do
        let ks' ← mapM' (narrowAt n kt) ks.toList
        let vs' ← mapM' (narrowAt n vt) vs.toList
        pure (.map (isNat vt) (.ofList ks') (.ofList vs'))
      else .ok v
    | .mk (.path ⟨[m], _⟩ [et]) _, .set xs =>
      if m.text = "Set" then do pure (.set (.ofList (← mapM' (narrowAt n et) xs.toList))) else .ok v
    | .mk (.path ⟨[m], _⟩ [et]) _, .seq xs =>
      if m.text = "Seq" then do pure (.seq (.ofList (← mapM' (narrowAt n et) xs.toList))) else .ok v
    | _, _ => .ok v

def narrow : TypeExpr → Val → Res Val := narrowAt 8

def bindParams (env : Env) : List Param → List Val → Res Env
  | [], [] => .ok env
  | .mk x t _ :: ps, v :: vs => do
    let v ← narrow t v
    bindParams (env.bind x.text v) ps vs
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

/-- A block's statements in order. `let` binds, `require` is a gap in a pure block. -/
def blockWith (ev : Env → Expr → Res Val) (env : Env) : List Stmt → Expr → Res Val
  | [], tail => ev env tail
  | .let_ p ty e s :: rest, tail =>
    match patternName p, ty.any isNat with
    | some x, false => do
      let v ← ev env e
      let v ← match ty with | some t => narrow t v | none => pure v
      blockWith ev (env.bind x v) rest tail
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
def assemble (decls : List FieldDecl) (written : List (String × Val)) (base : Option Val)
    (s : Span) : Res (List Val) :=
  mapM' (fun (d : FieldDecl) =>
      match Ident.lookup d.name.text written, base with
      | some v, _ => narrow d.ty v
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

/-- Nested binder environments, first binder outermost, each domain in canonical order. -/
def bindersWith (dom : Env → Domain → Res (List Val)) (env : Env) : List Binder → Res (List Env)
  | [] => .ok [env]
  | b :: bs =>
    match binderParts b with
    | (some x, d) => do
      let vs ← dom env d
      let envs ← mapM' (fun v => bindersWith dom (env.bind x v) bs) vs
      pure envs.flatten
    | (none, _) => .gap (.frame "binder pattern")

def isSelf : Expr → Bool
  | .mk .selfValue _ => true
  | _ => false

/-- The value of a place that cannot fault: a name, `self`, a field, a present table key. -/
def peek (ctx : Ctx) (env : Env) : Nat → Expr → Option Val
  | 0, _ => none
  | _ + 1, .mk (.path ⟨[x], _⟩) _ => match resolveName ctx env x.text with
    | .ok v => some v
    | _ => none
  | _ + 1, .mk .selfValue _ => env.self
  | n + 1, .mk (.field b f) _ => match peek ctx env n b with
    | some (.record _ ns vs) => field f.text ns vs.toList
    | _ => none
  | n + 1, .mk (.index b k) _ => match peek ctx env n b, peek ctx env n k with
    | some (.map _ ks vs), some key => lookup key ks.toList vs.toList
    | _, _ => none
  | _, _ => none

/-- An operand known to be an integer without evaluating anything that can fault. In a
well-typed `-` both operands share a type, so one integer operand settles the other. -/
def isInt (ctx : Ctx) (env : Env) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e@(.mk k _) =>
    match k with
    | .int _ => true
    | .unary .neg a => isInt ctx env n a
    | .binary op a b =>
      (op == .add || op == .sub || op == .mul || op == .div || op == .rem) &&
        (isInt ctx env n a || isInt ctx env n b)
    | .method r m [] => m.text = "len" && !isSelf r
    | .if_ _ (.mk [] t _) (some o) => isInt ctx env n t || isInt ctx env n o
    | .block (.mk [] t _) => isInt ctx env n t
    | _ => match peek ctx env n e with
      | some (.int _) => true
      | _ => false

def builtin (m : String) (arity : Nat) : Bool :=
  (m = "len" && arity = 0) || (m = "update" && arity = 2)

/-- Whether the outermost construct is in the fragment, decided from the source and the
environment alone. `eval` consults it before evaluating any operand, so an unsupported
construct is a gap however its operands would behave (`support_first`). A method on
`self` is a state helper; on anything else it is a built-in. -/
def support (ctx : Ctx) (env : Env) (n : Nat) : Expr → Option Gap
  | .mk (.binary .intersect _ _) s => some (.construct "set intersection" s)
  | .mk (.binary .sub a b) s =>
    if isInt ctx env n a || isInt ctx env n b then none else some (.construct "set difference" s)
  | .mk (.method r m args) s =>
    let ok := if isSelf r then (method? ctx .fn m.text).isSome else builtin m.text args.length
    if ok then none else some (.construct "method" s)
  | .mk (.call (.mk (.path ⟨segs, _⟩) _) args) s =>
    match segs, ctorCall? ctx segs with
    | _, some (_, _, tys) =>
      if tys.length = args.length then none else some (.construct "constructor arguments" s)
    | [f], none => if (function? ctx f.text).isSome then none else some (.construct "call" s)
    | _, none => some (.construct "call" s)
  | .mk (.struct p _ _ _) s =>
    let ok := match p.segments with
      | [x] => x.text == "Self" || x.text == ctx.frame.state.name.text
      | _ => false
    if ok then none else some (.construct "record type" s)
  | .mk (.quant q _ _) s =>
    if q == .all || q == .exists_ then none else some (.construct "quantifier" s)
  | .mk (.mapOf (.mk (.path ⟨[x], _⟩) _) _ [b]) s =>
    match binderParts b with
    | (some y, _) => if x.text = y then none else some (.construct "table key" s)
    | _ => some (.construct "table binder" s)
  | .mk (.mapOf _ _ _) s => some (.construct "expression" s)
  | _ => none

mutual
def eval : Nat → Ctx → Env → Expr → Res Val
  | 0, _, _, _ => .gap .fuel
  | n + 1, ctx, env, e@(.mk k s) =>
    let ev := eval n ctx
    match support ctx env n e with
    | some g => .gap g
    | none =>
    match k with
    | .bool b => .ok (.bool b)
    | .int z => if inRange z then .ok (.int z) else .gap (.construct "literal" s)
    | .path ⟨[x], _⟩ => resolveName ctx env x.text
    | .path ⟨[t, c], _⟩ => qualified ctx t.text c.text
    | .selfValue => match env.self with | some v => .ok v | none => .gap (.name "self")
    | .set xs => do
      let vs ← mapM' (ev env) xs
      match canon vs with
      | some c => pure (.set (.ofList c))
      | none => .gap (.construct "set element" s)
    | .seq xs => do pure (.seq (.ofList (← mapM' (ev env) xs)))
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
      pure (.bool (decide (x.erase = y.erase)))
    | .binary .ne a b => do
      let x ← ev env a
      let y ← ev env b
      pure (.bool (decide (x.erase ≠ y.erase)))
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
      | .set xs => pure (.bool (decide (x.erase ∈ xs.toList.map Val.erase)))
      | _ => .gap (.construct "membership" s)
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
      | .map _ ks vs, _ => match lookup k ks.toList vs.toList with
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
      let vs ← assemble st.fields written b s
      pure (.record st.name.text (st.fields.map (·.name.text)) (.ofList vs))
    | .method r m args => do
      let recv ← ev env r
      let vs ← mapM' (fun a => ev env (argValue a)) args
      if isSelf r then
        match method? ctx .fn m.text with
        | some f => do
          let e ← bindParams ⟨[], some recv⟩ f.params vs
          narrow f.ret (← evalBlock n ctx e f.body)
        | none => .gap (.construct "method" s)
      else
      match m.text, recv, vs with
      | "len", .set xs, [] => pure (.int xs.toList.length)
      | "len", .map _ ks _, [] => pure (.int ks.toList.length)
      | "len", .seq xs, [] => pure (.int xs.toList.length)
      | "update", .map nat ks ws, [k, v] =>
        if nat && (match v with | .int z => decide (z < 0) | _ => false) then .fault else
        match replace k v ks.toList ws.toList with
        | some ws' => pure (.map nat ks (.ofList ws'))
        | none => .gap (.construct "table key" s)
      | _, _, _ => .gap (.construct "method receiver" s)
    | .call (.mk (.path ⟨segs, _⟩) _) args => do
      match segs, ctorCall? ctx segs with
      | _, some (t, i, tys) => do
        let vs ← mapM' (fun a => ev env (argValue a)) args
        let vs ← mapM' (fun (ty, v) => narrow ty v) (tys.zip vs)
        pure (.ctor t i (.ofList vs))
      | [f], none =>
        match function? ctx f.text with
        | some fn => do
          let vs ← mapM' (fun a => ev env (argValue a)) args
          let e ← bindParams ⟨[], none⟩ fn.params vs
          narrow fn.ret (← evalBlock n ctx e fn.body)
        | none => .gap (.construct "call" s)
      | _, none => .gap (.construct "call" s)
    | .quant q bs body => do
      let envs ← bindersWith (domain n ctx) env bs
      match q with
      | .all => allOf (fun e => evalBlock n ctx e body) envs
      | .exists_ => anyOf (fun e => evalBlock n ctx e body) envs
      | _ => .gap (.construct "quantifier" s)
    | .mapOf _ v [b] => do
      match binderParts b with
      | (some y, d) => do
        let ks ← domain n ctx env d
        let vs ← mapM' (fun k => ev (env.bind y k) v) ks
        pure (.map false (.ofList ks) (.ofList vs))
      | _ => .gap (.construct "table binder" s)
    | _ => .gap (.construct "expression" s)

def evalBlock : Nat → Ctx → Env → Block → Res Val
  | 0, _, _, _ => .gap .fuel
  | n + 1, ctx, env, .mk ss t _ => blockWith (eval n ctx) env ss t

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
def runBlockWith (ev : Env → Expr → Res Val) (rn : Env → Expr → Run) (env : Env) :
    List Stmt → Expr → Run
  | [], tail => rn env tail
  | .let_ p ty e s :: rest, tail =>
    match patternName p, ty.any isNat with
    | some x, false => match ev env e >>= fun v => match ty with | some t => narrow t v | none => pure v with
      | .ok v => runBlockWith ev rn (env.bind x v) rest tail
      | .fault => .done [] true
      | .gap g => .gap g
    | _, _ => .gap (.construct "let pattern" s)
  | .require c _ :: rest, tail =>
    match boolOf (ev env c) with
    | .ok true => runBlockWith ev rn env rest tail
    | .ok false => .done [] false
    | .fault => .done [] true
    | .gap g => .gap g
  | .requireLet _ _ s :: _, _ => .gap (.construct "require let" s)

def run : Nat → Ctx → Env → Expr → Run
  | 0, _, _, _ => .gap .fuel
  | n + 1, ctx, env, e@(.mk k s) =>
    let block := fun (env : Env) (b : Block) => runBlockWith (eval n ctx) (run n ctx) env (blockParts b).1 (blockParts b).2
    match k with
    | .block b => block env b
    | .if_ c t o =>
      match boolOf (eval n ctx env c), o with
      | .ok true, _ => block env t
      | .ok false, some o => run n ctx env o
      | .ok false, none => .gap (.construct "if without else" s)
      | .fault, _ => .done [] true
      | .gap g, _ => .gap g
    | .any bs body =>
      match bindersWith (domain n ctx) env bs with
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
            bindParams ⟨[], some recv⟩ f.params vs) with
        | .ok env' => block env' f.body
        | .fault => .done [] true
        | .gap g => .gap g
      | none => Run.ofRes (eval n ctx env e)
    | _ => Run.ofRes (eval n ctx env e)

end SourceSem
