import ExpandedSystem

namespace F0.Canonical.Eval
open Surface SourceSem

abbrev Records := List StructItem

def shape (st : StructItem) : Val → Bool
  | .record name ns vs => name == st.name.text && ns == st.fields.map (·.name.text) &&
      vs.toList.length == ns.length
  | _ => false

def nested (ctx : Ctx) (ds : Records) : TypeExpr → Option StructItem
  | .mk (.path p []) _ => F0.Loading.recordAt ds ctx.frame.state.name.text p
  | _ => none

/-- One declared record level. A deeper or unknown leaf remains a gap. -/
def store (ctx : Ctx) (ds : Records) (t : TypeExpr) (v : Val) : Res Val := do
  let some st := nested ctx ds t | narrow ctx t v
  unless shape st v do .gap (.frame "record identity")
  let .record _ _ vs := v | .gap (.frame "record value")
  let _ ← mapM' (fun (d,w) => narrow ctx d.ty w) (st.fields.zip vs.toList)
  return v

def record (ctx : Ctx) (ds : Records) (env : Env) (ev : Expr → Res Val)
    (p : Path) (fs : List (Ident × Option Expr)) (base : Option Expr) (s : Span) : Res Val := do
  let some st := F0.Loading.recordAt ds ctx.frame.state.name.text p | .gap (.construct "record type" s)
  if let some why := recordIssue st p fs base then .gap (.construct why s)
  let written ← mapM' (fun (id,e) => do
    let w ← match e with
      | some e => ev e
      | none => resolveName ctx env id.text
    pure (id.text,w)) fs
  let spread ← match base with
    | none => pure []
    | some e => do
      let w ← ev e
      unless shape st w do .gap (.construct "spread" s)
      let .record _ ns vs := w | .gap (.construct "spread" s)
      pure (ns.zip vs.toList)
  let values ← mapM' (fun d => do
    let some w := Ident.lookup d.name.text (written ++ spread) | .gap (.name d.name.text)
    store ctx ds d.ty w) st.fields
  return .record st.name.text (st.fields.map (·.name.text)) (.ofList values)

def difference (ctx : Ctx) (ty : VTy) (x y : Val) : Res Val := do
  let .set xs ← narrowV ctx (.set ty) x | .gap (.frame "set lhs")
  let .set ys ← narrowV ctx (.set ty) y | .gap (.frame "set rhs")
  return .set (.ofList (xs.toList.filter fun v => !decide (v ∈ ys.toList)))

/-- Extend the reached expression forms only. The pure block combinator
keeps lexical binding, and calls evaluate receiver and arguments in caller
order before installing a fresh environment for the selected state helper. -/
def value (ctx : Ctx) (ds : Records) : Nat → Env → Expr → Res Val
  | 0, _, _ => .gap .fuel
  | n+1, env, e@(.mk k s) =>
    let ev := value ctx ds n env
    let block := fun (en : Env) (b : Block) =>
      blockWith ctx (value ctx ds n) (fun a => tyOf ctx n a.tys) en (blockParts b).1 (blockParts b).2
    let ty := tyOf ctx n env.tys
    match k with
    | .method r m args =>
      if args.any (fun | .mk label _ => label.isSome) then .gap (.construct "argument label" s) else
      match ty r, m.text, args with
      | some .state, _, _ => do
        let some f := method? ctx .fn m.text | .gap (.construct "method" s)
        unless args.length == f.params.length do
          .gap (.construct "method arguments" s)
        let recv ← ev r
        unless shape ctx.frame.state recv do .gap (.construct "method receiver" s)
        let vs ← mapM' (fun a => ev (argValue a)) args
        let en ← bindParams ctx ⟨[], some recv, []⟩ f.params vs
        narrow ctx f.ret (← block en f.body)
      | some (.set _), "is_empty", [] => do
        let .set xs ← ev r | .gap (.construct "set receiver" s)
        return .bool xs.toList.isEmpty
      | some (.seq t), "push", [.mk none x] => do
        let .seq xs ← ev r | .gap (.construct "sequence receiver" s)
        let y ← narrowV ctx t (← ev x)
        return .seq (.ofList (xs.toList ++ [y]))
      | some (.map kt vt), "update", [.mk none k, .mk none w] => do
        let .map ks ws ← ev r | .gap (.construct "map receiver" s)
        let key ← narrowV ctx kt (← ev k)
        let v ← narrowV ctx vt (← ev w)
        let some ys := replace key v ks.toList ws.toList | .gap (.construct "table key" s)
        return .map ks (.ofList ys)
      | _, _, _ => eval (n+1) ctx env e
    | .call (.mk (.path ⟨segs,_⟩) _) args => do
      unless args.all (fun | .mk label _ => label.isNone) do .gap (.construct "call labels" s)
      if let some (t,i,ts) := ctorCall? ctx segs then
        unless ts.length == args.length do .gap (.construct "constructor arguments" s)
        let vs ← mapM' (fun a => ev (argValue a)) args
        let ws ← mapM' (fun (t,w) => narrow ctx t w) (ts.zip vs)
        return .ctor t i (.ofList ws)
      let [id] := segs | .gap (.construct "call" s)
      let some f := function? ctx id.text | .gap (.name id.text)
      unless args.length == f.params.length do .gap (.construct "argument count" s)
      let vs ← mapM' (fun a => ev (argValue a)) args
      let en ← bindParams ctx ⟨[], none, []⟩ f.params vs
      narrow ctx f.ret (← block en f.body)
    | .quant q bs body => do
      let envs ← bindersWith (domain n ctx) (fun a => domainTyWith ctx (tyOf ctx n a.tys)) env bs
      match q with
      | .all => allOf (fun a => block a body) envs
      | .exists_ => anyOf (fun a => block a body) envs
      | _ => .gap (.construct "quantifier" s)
    | .unary .not a => do return .bool (!(← boolOf (ev a)))
    | .field b@(.mk (.field a key) _) f => do
      let some .state := ty a | .gap (.construct "field owner" s)
      let some d := stateField? ctx key.text | .gap (.name key.text)
      let some st := nested ctx ds d.ty | eval (n+1) ctx env e
      unless st.fields.any (·.name.text == f.text) do .gap (.name f.text)
      let w ← store ctx ds d.ty (← ev b)
      let .record _ ns vs := w | .gap (.construct "field read" s)
      let some v := field f.text ns vs.toList | .gap (.name f.text)
      return v
    | .struct p [] fs base => record ctx ds env ev p fs base s
    | .block b => block env b
    | .if_ c t (some o) => do
      if ← boolOf (ev c) then block env t else ev o
    | .binary .sub a b => do
      if let .mk (.setOf (.mk (.path ⟨[x],_⟩) _) [.mk p (.type t) _] none) _ := a then
        let some (.atoms owner) := ofType ctx t | .gap (.construct "set domain" s)
        unless patternName p == some x.text && ty b == some (.set (.atoms owner)) do
          .gap (.construct "set binder" s)
        let xs ← typeDomain ctx t
        return ← difference ctx (.atoms owner) (.set (.ofList xs)) (← ev b)
      if let some (.set t) := ty a then
        unless ty b == some (.set t) do .gap (.construct "set difference" s)
        let x ← ev a
        return ← difference ctx t x (← ev b)
      if let some g := support ctx env n e then .gap g
      arith .sub (← intOf (← ev a)) (← intOf (← ev b)) s
    | .binary .eq a b => do return .bool (decide ((← ev a) = (← ev b)))
    | .binary .ne a b => do return .bool (decide ((← ev a) ≠ (← ev b)))
    | .binary .add a b => do arith .add (← intOf (← ev a)) (← intOf (← ev b)) s
    | .binary .le a b => do arith .le (← intOf (← ev a)) (← intOf (← ev b)) s
    | _ => eval (n+1) ctx env e

/-- Admit a complete shorthand record binding in declaration order only. -/
def unpack (ctx : Ctx) (ds : Records) (env : Env) (p : Path)
    (fields : List (Ident × Option Pattern)) (w : Val) : Res Env := do
  let some st := F0.Loading.recordAt ds ctx.frame.state.name.text p | .gap (.frame "pattern type")
  unless fields.all (·.2.isNone) && fields.map (·.1.text) == st.fields.map (·.name.text) &&
      shape st w do .gap (.frame "record pattern")
  let .record _ _ vs := w | .gap (.frame "pattern value")
  let pairs ← mapM' (fun (d,v) => do pure (d, ← narrow ctx d.ty v)) (st.fields.zip vs.toList)
  return pairs.foldl (fun a (d,v) => a.bind d.name.text v (ofType ctx d.ty)) env

def actionBlock (ctx : Ctx) (ds : Records) (ev : Env → Expr → Res Val)
    (ty : Env → Expr → Option VTy) (rn : Env → Expr → Run) (env : Env) :
    List Stmt → Expr → Run
  | .require c _ :: ss, t =>
    match boolOf (ev env c) with
    | .ok true => actionBlock ctx ds ev ty rn env ss t
    | .ok false => .done [] false
    | .fault => .done [] true
    | .gap g => .gap g
  | .let_ (.mk (.named p fs false) _) none e _ :: ss, t =>
    match ev env e >>= unpack ctx ds env p fs with
    | .ok a => runBlockWith ctx ev ty rn a ss t
    | .gap g => .gap g
    | .fault => .done [] true
  | ss, t => runBlockWith ctx ev ty rn env ss t

def actions (ctx : Ctx) (ds : Records) : Nat → Env → Expr → Run
  | 0, _, _ => .gap .fuel
  | n + 1, env, e@(.mk k s) =>
    let block := fun (en : Env) (b : Block) =>
      actionBlock ctx ds (value ctx ds n) (fun a => tyOf ctx n a.tys)
        (actions ctx ds n) en (blockParts b).1 (blockParts b).2
    match k with
    | .block b => block env b
    | .if_ _ _ none => .gap (.construct "if without else" s)
    | .if_ c t (some o) =>
      match boolOf (value ctx ds n env c) with
      | .ok true => block env t
      | .ok false => actions ctx ds n env o
      | .fault => .done [] true
      | .gap g => .gap g
    | .any bs body =>
      match bindersWith (domain n ctx) (fun env d => domainTyWith ctx (tyOf ctx n env.tys) d) env bs with
      | .ok envs =>
        Run.concat (envs.map fun env' => match body with
          | .arms arms => Run.concat (arms.map (actions ctx ds n env'))
          | .block b => block env' b)
      | .fault => .done [] true
      | .gap g => .gap g
    | .method r m args =>
      if args.any (fun | .mk label _ => label.isSome) then .gap (.construct "argument label" s) else
      match (if isSelf r then method? ctx .action m.text else none) with
      | some f =>
        match (do
            let recv ← value ctx ds n env r
            let vs ← mapM' (fun a => value ctx ds n env (argValue a)) args
            bindParams ctx ⟨[], some recv, []⟩ f.params vs) with
        | .ok env' => block env' f.body
        | .fault => .done [] true
        | .gap g => .gap g
      | none => Run.ofRes (value ctx ds n env e)
    | _ => Run.ofRes (value ctx ds n env e)

def stepWith (ctx : Ctx) (ds : Records) (v : Val) : Run :=
  let b := ctx.frame.next.body
  actions ctx ds budget ⟨[],some v,[]⟩ (.mk (.block b) (blockSpan b))

/-- A nested record contributes to the same generated slot. Inspect
all declared leaves even after a bound, so an unknown type stays a gap. -/
def generated (ctx : Ctx) (ds : Records) (v : Val) : Res (Option Pred) := do
  let fr := ctx.frame
  let .record _ ns vs := v | .gap (.frame "state value")
  unless shape fr.state v do .gap (.frame "state identity")
  let rows ← mapM' (fun (d : FieldDecl) => do
    let some w := field d.name.text ns vs.toList | .gap (.name d.name.text)
    let some st := nested ctx ds d.ty | do
      if ← ExpandedSystem.marked fr d.ty then return some (← withinType fr d.ty w)
      return none
    unless shape st w do .gap (.frame "nested identity")
    match ← ExpandedSystem.generated {fr with state := st} w with
    | none => return none
    | some (.verdict .holds) => return some true
    | some (.verdict .fails) => return some false
    | _ => .gap (.frame "nested predicate")) fr.state.fields
  if rows.all Option.isNone then return none
  return some (.verdict (if rows.all (·.getD true) then .holds else .fails))

def diagnostic (ctx : Ctx) (ds : Records) (v : Val) (result : Run) : Res (Option Failure) :=
  let first := match generated ctx ds v with
    | .ok p => p.toList
    | .fault => [.verdict .faults]
    | .gap g => [.gap g]
  let ps := first ++ ctx.frame.requests.map fun (_,f) =>
    predOf (value ctx ds budget ⟨[],some v,[]⟩ (.mk (.block f.body) (blockSpan f.body)))
  ExpandedSystem.priority ctx result ps

end F0.Canonical.Eval
