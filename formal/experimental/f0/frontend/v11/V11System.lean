import V11Elab
import V11Admit

/-!
# Loading, stepping and what is proved

`read` takes models without constraints, and `V11Constrain.readC` all models. Both load through
`loadWith`, so there is one program and one evaluator. `V11Admit.admit` decides what is read. The
settings it omits and the refinements it leaves pending are stated in the `scope` of a `Program`.
Loading runs in the order the engine does: constants, constants within their declared ranges,
assumptions, `init`.
-/

namespace F0.V11
open Surface
open SourceSem (Gap Res Failure LoadStop Pred Verdict)
open F0.Canonical (Coverage)

structure Program where
  scope : Coverage
  prog : Prog
  next : Nat
  /-- Function indices in list order. -/
  invariants : List Nat
  /-- The state type, with every part that states no bound erased. -/
  state : Ty
  /-- Does the state type state a bound? If so slot 0 is the range check. -/
  bounded : Bool
  deadlock : Bool
  /-- The predicate that `terminal` names. Where it holds, having no successor is no deadlock. -/
  terminal : Option Nat := none
  starts : List V

inductive Refusal where
  /-- The linker or the safety projection turned the source away. -/
  | admission (why : String)
  /-- The elaborator or the loader has no meaning for something it reached. -/
  | gap (why : Gap)
  /-- The model has no initial state to check, for a reason the engine also gives. -/
  | stop (why : LoadStop)

def coverageOf (p : Loading.Plan) : Coverage :=
  let excluded := p.view.metadata.excluded.map fun
    | (.set key .., i) => (key.text, i)
    | (_, i) => ("?", i)
  let pending := p.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))
  match excluded, pending with
  | [], [] => .full
  | _, _ => .projected excluded pending

/-- v1.1 reports the same scope as v1.0 for the same plan. -/
theorem coverageOf_eq (c : F0.Canonical.Context) : coverageOf c.plan = c.coverage := rfl

/-! ## The environment -/

namespace Specialize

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

def ofFn (f : FnItem) : List Node := f.params.map ofParam ++ .type f.ret :: ofBlock f.body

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

/-- Walk the same nodes as function specialization, keeping the type annotations. -/
def writtenTypes : Nat → Node → List TypeExpr
  | 0, _ => []
  | n + 1, x =>
    let rest := (parts x).flatMap (writtenTypes n)
    match x with
    | .type t => t :: rest
    | _ => rest

end Specialize

/-- Written applications of a declaration, in source order and without duplicates. -/
def writtenInstances (items : List Item) (owner : String) (arity : Nat) :
    List (String × List TypeExpr) := Id.run do
  let mut rows : List (String × List TypeExpr) := []
  for item in items do
    for t in (Specialize.ofItem item).flatMap (Specialize.writtenTypes depth) do
      let .mk (.path ⟨[x], _⟩ ts) _ := t | continue
      unless x.text == owner && ts.length == arity do continue
      let some name := instanceType depth t | continue
      if rows.any (·.1 == name) then continue
      rows := (name, ts) :: rows
  return rows.reverse

/-- Substitute the arguments before building the ordinary table of payloads and range checks. -/
def dataInstances (items : List Item) (owner : Ident) (ps : List Ident)
    (make : List (String × TypeExpr) → Decl) : M (List (String × Decl)) := do
  unless distinct (ps.map (·.text)) && !builtinTypes.contains owner.text do
    no "generic declaration" owner.span
  return (writtenInstances items owner.text ps.length).map fun (name, ts) =>
    (name, make ((ps.map (·.text)).zip ts))

def declsOf (items : List Item) (es : List ModelEntry) : M (List (String × Decl)) := do
  let rows ← items.mapM fun
    | .struct ⟨n, [], fs, _, _⟩ => pure [(n.text, Decl.struct fs)]
    | .struct r => dataInstances items r.name r.typeParams fun sub =>
        .struct (r.fields.map fun f => { f with ty := Specialize.substType sub depth f.ty })
    | .type ⟨n, [], .variant cs, _⟩ => pure [(n.text, Decl.variant cs)]
    | .type ⟨n, [], .atoms, s⟩ =>
      match es.filterMap fun | .atoms t xs _ => if t.text == n.text then some xs else none | _ => none with
      | [xs] => pure [(n.text, Decl.atoms (xs.map (·.text)))]
      | _ => no "atom domain" s
    | _ => pure []
  pure rows.flatten

def aliasesOf (items : List Item) : List (String × TypeExpr) :=
  items.filterMap fun | .type ⟨n, [], .alias t, _⟩ => some (n.text, t) | _ => none

/-- An unbounded inherent impl over distinct parameters has one method
signature for every written receiver type. A body that itself needs type
substitution is outside this fragment. Never resolve its parameters globally. -/
def instanceMethods (items : List Item) (i : ImplItem) : List Callable := Id.run do
  let ps := i.typeParams.map (·.text)
  unless i.traitPath.isNone && i.bounds.isEmpty && i.traitArgs.isEmpty &&
      !ps.isEmpty && distinct ps && ps.length == i.tyArgs.length do return []
  let mut vars : List String := []
  for arg in i.tyArgs do
    let .mk (.path ⟨[x], _⟩ []) _ := arg | return []
    unless ps.contains x.text && !vars.contains x.text do return []
    vars := x.text :: vars
  let mut out : List Callable := []
  for (name, ts) in writtenInstances items i.ty.text ps.length do
    let sub := Specialize.substType (vars.reverse.zip ts) depth
    for f in i.items do
      unless f.kind == .fn && f.typeParams.isEmpty do continue
      let annotations := (Specialize.ofBlock f.body).flatMap (Specialize.writtenTypes depth)
      if annotations.any (fun | .mk (.path ⟨[x], _⟩ _) _ => ps.contains x.text | _ => false) then
        continue
      let params := f.params.map fun (.mk x t s) => Param.mk x (sub t) s
      out := ⟨name, { f with params, ret := sub f.ret }⟩ :: out
  return out.reverse

def callablesOf (action : Bool) (items : List Item) : List Callable :=
  let want := fun (f : FnItem) => match f.kind with
    | .action => action
    | .fn => !action
  items.flatMap fun
    | .impl i => if i.traitPath.isNone && i.typeParams.isEmpty && i.tyArgs.isEmpty then
        (i.items.filter want).map (⟨i.ty.text, ·⟩)
      else if action then [] else instanceMethods items i
    | .struct s => if !action && s.typeParams.isEmpty then
        (s.derived.filter want).map (⟨s.name.text, ·⟩) else []
    | .fn f => if want f then [⟨"", f⟩] else []
    | _ => []

/-- Names must be unambiguous. The reader never picks one of two declarations. -/
def unambiguous (env : Env) : Bool :=
  distinct (env.decls.map (·.1) ++ env.aliases.map (·.1)) &&
  distinct ((env.funcs ++ env.acts).map fun c => c.owner ++ "::" ++ c.item.name.text) &&
  env.decls.all fun (owner, d) => match d with
    | .atoms xs => distinct xs
    | .struct fs => distinct (fs.map (·.name.text)) &&
        fs.all fun f => !env.derived.contains (owner, f.name.text)
    | .variant cs => distinct (cs.map (·.name.text)) && cs.all fun c => match c.payload with
      | .named fs => distinct (fs.map (·.name.text))
      | _ => true

/-! ## Constants -/

structure Given where
  name : String
  entry : Nat
  type : TypeExpr
  value : Expr

def givens (items : List Item) (es : List ModelEntry) : M (List Given) := do
  let bound := es.zipIdx.filterMap fun
    | (.const n v _, i) => some (n.text, i, v)
    | _ => none
  let consts := items.filterMap fun | .const c => some c | _ => none
  unless distinct (consts.map (·.name.text)) && distinct (bound.map (·.1)) do
    throw (.frame "repeated constant")
  for (x, _) in bound do
    unless consts.any (·.name.text == x) do throw (.name x)
  consts.mapM fun c => match bound.find? (·.1 == c.name.text), c.value with
    | some (x, i, v), none => pure ⟨x, i, c.ty, v⟩
    | none, some v => pure ⟨c.name.text, es.length, c.ty, v⟩
    | some _, some _ => no "constant bound twice" c.span
    | none, none => throw (.name c.name.text)

inductive Load (α : Type) where
  | ok (a : α)
  | gap (g : Gap)
  | stop (s : LoadStop)

instance : Monad Load where
  pure := .ok
  bind x f := match x with | .ok a => f a | .gap g => .gap g | .stop s => .stop s

def Load.of {α} : M α → Load α
  | .ok a => .ok a
  | .error g => .gap g

/-- Evaluate a closed expression, compiling the functions it calls. -/
def closed (env : Env) (t : Ty) (e : Expr) : M (Res V) := do
  let c ← (elaborator elabFuel env).check [] t e
  let p ← link env (coreCalls budget c)
  pure (eval p budget [] c)

/-- One pass over the waiting constants. A constant that names another waiting one waits. -/
def constPass (env : Env) : List Given → List Given → Load (Env × List Given)
  | [], later => pure (env, later.reverse)
  | g :: rest, later =>
    let step : M (Ty × Res V) := do
      let t ← typeOf env depth g.type
      pure (t, ← closed env t g.value)
    match step with
    | .ok (t, .ok v) =>
      constPass { env with
        consts := env.consts ++ [(g.name, t, v)]
        waiting := env.waiting.filter (· != g.name) } rest later
    | .ok (_, .fault) => .stop (.binding g.name g.entry)
    | .ok (_, .gap w) => .gap w
    | .error (.name x) =>
      if env.waiting.contains x then constPass env rest (g :: later) else .gap (.name x)
    | .error w => .gap w

def constants : Nat → Env → List Given → Load Env
  | _, env, [] => pure env
  | 0, _, g :: _ => .gap (.name g.name)
  | n + 1, env, gs => do
    let (env, rest) ← constPass env gs []
    constants n env rest

/-! ## Bounds -/

def holdsRange (defs : Defs) : Nat → List Nat → Ty → Bool
  | 0, _, _ => true
  | n + 1, seen, t => match t with
    | .range _ _ => true
    | .opt t | .set t | .seq t => holdsRange defs n seen t
    | .map k v | .res k v => holdsRange defs n seen k || holdsRange defs n seen v
    | .tuple ts => ts.any (holdsRange defs n seen)
    | .data d => !seen.contains d && match nth defs d with
      | some cs => cs.any (·.any (holdsRange defs n (d :: seen)))
      | none => true
    | _ => false

/-- Erase the parts of a type that state no bound: `never` admits every value. -/
def erase (defs : Defs) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => if !holdsRange defs typeDepth [] t then .never else match t with
    | .opt t => .opt (erase defs n t)
    | .set t => .set (erase defs n t)
    | .seq t => .seq (erase defs n t)
    | .map k v => .map (erase defs n k) (erase defs n v)
    | .res t e => .res (erase defs n t) (erase defs n e)
    | .tuple ts => .tuple (ts.map (erase defs n))
    | t => t

def defsOf (env : Env) : M Defs := do
  let raw ← (List.range env.decls.length).mapM fun i => do
    pure ((← signature env i).map (·.map (·.2)))
  pure (raw.map (·.map (·.map (erase raw depth))))

/-! ## Loading -/

def functionNamed (env : Env) (owner name : String) : M Nat :=
  match callable env.funcs owner name with
  | some (i, f) => do
    unless f.params.isEmpty && f.selfParam.isSome == (owner != "") do
      throw (.frame "predicate signature")
    match ← result env owner f with
    | .bool => pure i
    | _ => throw (.frame "predicate signature")
  | none => throw (.name name)

/-- The two settings that cut the search. A `state` constraint judges one state, and a `step`
constraint judges a pair, the source first. -/
inductive FilterKind where
  | state
  | step
  deriving DecidableEq

/-- The predicate that a constraint names, by its place in the function table. For a step it is
exactly `fn(self, State) -> Bool`, where `self` is the source. -/
def predicateNamed (env : Env) (owner name : String) : FilterKind → M Nat
  | .state => functionNamed env owner name
  | .step => match callable env.funcs owner name with
    | some (i, f) => do
      let some d := declAt env owner | throw (.name owner)
      let [.mk _ t _] := f.params | throw (.frame "step predicate signature")
      unless f.selfParam.any (·.mode == .move) && sameTy depth (← typeOf { env with owner } depth t) (.data d) do
        throw (.frame "step predicate signature")
      match ← result env owner f with
      | .bool => pure i
      | _ => throw (.frame "step predicate signature")
    | none => throw (.name name)

def ofRes {α} : Res α → M α
  | .ok a => pure a
  | .gap g => throw g
  | .fault => throw (.frame "setting")

def listAt (es : List ModelEntry) (key : String) : M (List Expr) :=
  match SourceSem.settingAt es key with
  | none => pure []
  | some (_, v, _) => ofRes (SourceSem.readList v)

def assumptions (p : Prog) : Nat → List Nat → Load Unit
  | _, [] => pure ()
  | i, f :: fs => match eval p budget [] (.call f []) with
    | .ok (.bool true) => assumptions p (i + 1) fs
    | .ok (.bool false) => .stop (.assumptionFalse i)
    | .ok _ => .gap (.frame "assumption value")
    | .fault => .stop (.assumptionFault i)
    | .gap g => .gap g

def constBounds (defs : Defs) : List Given → List (String × Ty × V) → Load Unit
  | gs, (x, t, v) :: rest => match within defs typeDepth (erase defs depth t) v with
    | .ok true => constBounds defs gs rest
    | .ok false => .stop (.binding x (((gs.find? (·.name == x)).map (·.entry)).getD 0))
    | .fault => .gap (.frame "constant bound")
    | .gap g => .gap g
  | _, [] => pure ()

def rising : List V → Bool
  | v :: w :: vs => (match V.cmp v w with | .lt => true | _ => false) && rising (w :: vs)
  | _ => true

/-- Drop duplicates. A list already in order has none, which saves the quadratic pass. -/
def compact (vs : List V) : List V := if rising vs then vs else dedup vs

/-- Every reader starts with the same callable signatures and derived fields. -/
def initialEnv (items : List Item) (gs : List Given) (ds : List (String × Decl)) : Env :=
  { decls := ds
    aliases := aliasesOf items
    waiting := gs.map (·.name)
    funcs := callablesOf false items
    derived := items.flatMap fun
      | .struct s => s.derived.map fun f => (s.name.text, f.name.text)
      | _ => []
    acts := callablesOf true items }

/-- The types, functions and evaluated constants a model's expressions are read against. -/
def environment (items : List Item) (es : List ModelEntry) : Load (List Given × Env) := do
  let gs ← Load.of (givens items es)
  let env := initialEnv items gs (← Load.of (declsOf items es))
  if !unambiguous env then .gap (.frame "ambiguous declaration") else
  let env ← Load.of (unreserved env (gs.map (·.name)))
  -- Matching on the list evaluates it once, before the types that ask for it.
  let env := match disorderedDecls env with | [] => env | is => { env with disordered := is }
  let env ← constants gs.length env gs
  pure (gs, env)

/-- The entries that the loader reads. Refinement requests are read from the plan. -/
def entriesOf (model : ModelItem) : List ModelEntry :=
  model.entries.filter fun | .refines .. => false | _ => true

/-- A `test` tells a driver how to run a model against an implementation. It is no declaration that a
model could use, and no setting of one. -/
def isTest : Item → Bool
  | .test _ => true
  | _ => false

/-- Load a model, and compile further predicates of its state into the same function table. The
result gives their indices in order. `extra` has the constraints a model lists, by kind and name. -/
def loadWith (plan : Loading.Plan) (m : String) (extra : List (FilterKind × String)) :
    Load (Program × List Nat) := do
  let (_, all) ← Load.of (ofRes (SourceSem.entryItems plan.view.graph))
  -- The plan keeps every item, so a claim is still about the graph as written.
  let items := all.filter (!isTest ·)
  Load.of (ofRes (SourceSem.itemsRead items))
  let model ← Load.of (ofRes (SourceSem.selectModel m items))
  let es := entriesOf model
  Load.of (ofRes (SourceSem.entriesRead (es.filter (!isTerminal ·))))
  let (gs, env) ← environment items es
  let defs ← Load.of (defsOf env)
  constBounds defs gs env.consts
  let action := fun (key : String) => Load.of <| do
    let some (e, _) := SourceSem.setting es key | throw (.frame key)
    let some (o, a) := SourceSem.pair e | throw (.frame key)
    let some (i, f) := callable env.acts o.text a.text | throw (.name a.text)
    unless f.params.isEmpty do throw (.frame "action signature")
    pure (o.text, i, f.selfParam.isSome)
  let (owner, init, false) ← action "init" | .gap (.frame "init signature")
  let (owner', next, true) ← action "next" | .gap (.frame "next signature")
  if owner != owner' then .gap (.frame "init and next owners") else
  let some d := declAt env owner | .gap (.name owner)
  let .struct _ ← Load.of (decl env d) | .gap (.frame "state type")
  for (acts, i) in [(env.acts, init), (env.acts, next)] do
    let some c := nth acts i | .gap (.frame "state type")
    let t ← Load.of (result env owner c.item)
    if !sameTy depth t (.data d) then .gap (.frame "state type")
  let asms ← Load.of <| do
    (← listAt es "assumptions").mapM fun e => match SourceSem.bare e with
      | some f => functionNamed env "" f.text
      | none => throw (.frame "assumption name")
  let invs ← Load.of <| do
    (← listAt es "invariants").mapM fun e => match SourceSem.pair e with
      | some (o, f) => if o.text == owner then functionNamed env owner f.text
        else throw (.frame "invariant owner")
      | none => throw (.frame "invariant path")
  let deadlock ← Load.of <| match SourceSem.settingAt es "deadlock" with
    | none => pure Scope.DeadlockPolicy.absent
    | some (j, .mk (.bool b) s, _) => pure (.explicit j b s)
    | some (_, .mk _ s, _) => no "deadlock" s
  let terminal ← Load.of <| match SourceSem.settingAt es "terminal" with
    | none => pure none
    | some (_, e, s) => do
      unless deadlock.enabled do no "terminal without deadlock" s
      let some (o, f) := SourceSem.pair e | no "terminal path" s
      unless o.text == owner do no "terminal owner" s
      some <$> functionNamed env owner f.text
  -- A pending refinement is not proved here, but its map must still have a meaning.
  let maps ← Load.of <| plan.pending.mapM fun r => match r.request.map.segments with
    | [o, f] => match callable env.funcs o.text f.text with
      | some (i, _) => pure i
      | none => throw (.name f.text)
    | _ => throw (.frame "refinement map")
  let more ← Load.of (extra.mapM fun (kind, name) => predicateNamed env owner name kind)
  let linked ← Load.of <|
    link env ([(true, init), (true, next)] ++
      (asms ++ invs ++ terminal.toList ++ maps ++ more).map (false, ·))
  let prog := { linked with defs }
  assumptions prog 0 asms
  match run prog budget [] (.call init []) with
  | .gap g => .gap g
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done vs false => pure ({
      scope := coverageOf plan, prog, next, invariants := invs
      state := erase defs depth (.data d), bounded := holdsRange defs typeDepth [] (.data d)
      deadlock := deadlock.enabled, terminal, starts := compact vs }, more)

def load (plan : Loading.Plan) (m : String) : Load Program := do
  let (p, _) ← loadWith plan m []
  pure p

/-- The engine entry point for models without constraints. `V11Constrain.readC` takes both. -/
def read (g : Graph) (m : String) : Except Refusal Program :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match admit g m with
  | .error e => .error (.admission e)
  | .ok p => match load p m with
    | .ok q => .ok q
    | .gap w => .error (.gap w)
    | .stop w => .error (.stop w)

/-! ## Steps and failures -/

def Program.transition (p : Program) (v : V) : Run := run p.prog budget [] (.call p.next [.lit v])

def predOf : Res V → Pred
  | .ok (.bool true) => .verdict .holds
  | .ok (.bool false) => .verdict .fails
  | .ok _ => .gap (.frame "predicate value")
  | .fault => .verdict .faults
  | .gap g => .gap g

/-- The range check if the state type states a bound, then the invariants in list order. -/
def Program.slots (p : Program) (v : V) : List Pred :=
  (if p.bounded then
    [predOf ((within p.prog.defs typeDepth p.state v).bind fun b => .ok (.bool b))] else []) ++
  p.invariants.map fun f => predOf (eval p.prog budget [] (.call f [.lit v]))

/-- A state's successors, with duplicates, and its first failure: a fault in the step, the
lowest faulting slot, the lowest false slot, then a deadlock. A gap anywhere is no verdict.

As in the engine, `terminal` is asked last, and only of a state without successors. So it hides no
other failure and cuts no step (`terminal_hides`, `terminal_steps`). If it faults, that is the
fault of the slot after the last one. -/
def Program.look (p : Program) (v : V) : Res (List V × Option Failure) :=
  match p.transition v with
  | .gap g => .gap g
  | .done ws fault =>
    let ps := p.slots v
    match ps.find? SourceSem.isGap with
    | some (.gap g) => .gap g
    | _ =>
      if fault then .ok (ws, some .stepFault) else
      match SourceSem.firstIndex (· == .verdict .faults) 0 ps with
      | some i => .ok (ws, some (.predicateFault i))
      | none => match SourceSem.firstIndex (· == .verdict .fails) 0 ps with
        | some i => .ok (ws, some (.predicateFalse i))
        | none => match p.terminal with
          | none => .ok (ws, if p.deadlock && ws.isEmpty then some .deadlock else none)
          | some t => if !(p.deadlock && ws.isEmpty) then .ok (ws, none) else
            match predOf (eval p.prog budget [] (.call t [.lit v])) with
            | .verdict .holds => .ok (ws, none)
            | .verdict .fails => .ok (ws, some .deadlock)
            | .verdict .faults => .ok (ws, some (.predicateFault ps.length))
            | .gap g => .gap g

def Program.edges (p : Program) (v : V) : List V :=
  match p.look v with | .ok (ws, _) => dedup ws | _ => []

def Program.diagnostic (p : Program) (v : V) : Res (Option Failure) :=
  match p.look v with
  | .ok (_, f) => .ok f
  | .fault => .fault
  | .gap g => .gap g

/-- `terminal` makes a difference only to a state that is a deadlock without it. -/
theorem terminal_only (p : Program) (t : Option Nat) (v : V) :
    { p with terminal := t }.look v = { p with terminal := none }.look v ∨
      { p with terminal := none }.look v = .ok ([], some .deadlock) := by
  cases t with
  | none => exact .inl rfl
  | some t =>
    simp only [Program.look, Program.transition, Program.slots]
    split
    · exact .inl rfl
    · rename_i ws _ _
      split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · split
            · exact .inl rfl
            · cases d : p.deadlock <;> cases ws <;> simp

/-- So whatever `terminal` says, a state keeps every failure that is no deadlock. -/
theorem terminal_hides {p : Program} {t v f} (other : f ≠ .deadlock)
    (h : { p with terminal := none }.diagnostic v = .ok (some f)) :
    { p with terminal := t }.diagnostic v = .ok (some f) := by
  rcases terminal_only p t v with e | e
  · simpa only [Program.diagnostic, e] using h
  · simp only [Program.diagnostic, e, Res.ok.injEq, Option.some.injEq] at h
    exact absurd h.symm other

/-- And it cuts no step: a state with successors keeps them all. -/
theorem terminal_steps {p : Program} {t v ws f} (some : ws ≠ [])
    (h : { p with terminal := none }.look v = .ok (ws, f)) :
    { p with terminal := t }.look v = .ok (ws, f) := by
  rcases terminal_only p t v with e | e
  · rw [e, h]
  · rw [e] at h
    cases h
    exact absurd rfl some

inductive Reached (p : Program) : V → Prop where
  | start : v ∈ p.starts → Reached p v
  | step : Reached p v → w ∈ p.edges v → Reached p w

/-- A path of steps from a start, last state first. -/
def Program.path (p : Program) : List V → Prop
  | [] => False
  | [v] => v ∈ p.starts
  | w :: v :: vs => p.path (v :: vs) ∧ w ∈ p.edges v

def Program.Safe (p : Program) : Prop := ∀ v, Reached p v → p.diagnostic v = .ok none

def Program.Violation (p : Program) (tr : List V) (f : Failure) : Prop :=
  match tr with
  | [] => False
  | w :: rest => p.path (w :: rest) ∧
      (∀ v ∈ rest, p.diagnostic v = .ok none) ∧ p.diagnostic w = .ok (some f)

/-! ## The certified statements -/

def Bound (g : Graph) (m : String) (scope : Coverage) (p : Program) : Prop :=
  read g m = .ok p ∧ p.scope = scope

/-- The model loads, and no reachable state fails or has a gap, within the stated scope. -/
def Safe (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ p, Bound g m scope p ∧ p.Safe

/-- The model loads, and this trace is clean until its last state, whose first failure is `f`. -/
def Violation (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : Failure) : Prop :=
  ∃ p, Bound g m scope p ∧ p.Violation tr f

theorem path_reached {p : Program} : ∀ {tr v}, p.path (v :: tr) → Reached p v
  | [], _, h => .start h
  | _ :: _, _, h => .step (path_reached h.1) h.2

/-- No model is both. -/
theorem exclusive {g m scope scope' tr f} (s : Safe g m scope) : ¬ Violation g m scope' tr f := by
  rintro ⟨q, ⟨hq, _⟩, v⟩
  obtain ⟨p, ⟨hp, _⟩, safe⟩ := s
  cases Except.ok.inj (hp.symm.trans hq)
  cases tr with
  | nil => exact v
  | cons w rest =>
    have := safe w (path_reached v.1)
    rw [v.2.2] at this
    cases this

theorem mem_dedup {v : V} : ∀ {xs}, v ∈ dedup xs ↔ v ∈ xs
  | [] => by simp [dedup]
  | x :: xs => by
    simp only [dedup, List.mem_cons, List.mem_filter, mem_dedup (xs := xs), Bool.not_eq_true']
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr h.1
    · rintro (h | h)
      · exact .inl h
      · cases e : v.same x
        · by_cases c : v = x
          · exact .inl c
          · refine .inr ⟨h, ?_⟩
            cases k : x.same v
            · rfl
            · exact absurd (same_iff.mp k).symm c
        · exact .inl (same_iff.mp e)

theorem mem_compact {v : V} {xs} : v ∈ compact xs ↔ v ∈ xs := by
  unfold compact
  split
  · rfl
  · exact mem_dedup

theorem rising_ascending : ∀ {xs}, rising xs = true → Ascending xs
  | [], _ => trivial
  | [_], _ => ⟨by simp, trivial⟩
  | v :: w :: vs, h => by
    simp only [rising, Bool.and_eq_true] at h
    have vw : V.cmp v w = .lt := by
      have k := h.1
      split at k
      · assumption
      · cases k
    have ih := rising_ascending h.2
    refine ⟨fun x hx => ?_, ih⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact vw
    · exact cmp_trans vw (ih.1 x hx)

/-- So the shortcut keeps a list without duplicates, as `dedup` does. -/
theorem rising_nodup {xs} (h : rising xs = true) : xs.Nodup := by
  have a := rising_ascending h
  clear h
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun m => ?_, ih a.2⟩
    have := a.1 x m
    rw [cmp_refl] at this
    cases this

/-- Induction over an invariant of the reached states. -/
theorem inductionSafe {p : Program} (I : V → Prop) (initial : ∀ v ∈ p.starts, I v)
    (step : ∀ v, I v → ∃ ws, p.look v = .ok (ws, none) ∧ ∀ w ∈ ws, I w) : p.Safe := by
  have all : ∀ v, Reached p v → I v := by
    intro v h
    induction h with
    | start h => exact initial _ h
    | step _ e ih =>
      obtain ⟨ws, l, k⟩ := step _ ih
      simp only [Program.edges, l, mem_dedup] at e
      exact k _ e
  intro v h
  obtain ⟨ws, l, _⟩ := step v (all v h)
  simp only [Program.diagnostic, l]

end F0.V11
