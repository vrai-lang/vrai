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

/-! A model can choose a concrete state in its endpoints. Model composition has
already selected one model, so its receiver has one instantiation. Reuse the
linker's scoped walk for the fields, signatures and local type annotations. -/
namespace StateRoot

private def names (ts : List TypeExpr) : Option (List String) :=
  ts.mapM fun
    | .mk (.path ⟨[x], _⟩ []) _ => some x.text
    | _ => none

private def receiver (es : List ModelEntry) : Option (String × List String) := do
  let (.mk (.genericPath ⟨[o], _⟩ ts (some _)) _, _) ← SourceSem.setting es "init" | none
  guard (!ts.isEmpty)
  return (o.text, ← names ts)

/-- Only strip the type arguments from references to the same concrete receiver.
A mismatched path stays unreadable by the ordinary endpoint reader. -/
private def value (owner : String) (args : List String) (key : String) (e : Expr) : Expr :=
  let member := fun (e : Expr) => match e with
    | Expr.mk (.genericPath ⟨[o], _⟩ ts (some f)) s =>
      if o.text == owner && names ts == some args then .mk (.path ⟨[o, f], s⟩) s else e
    | _ => e
  if key == "invariants" then
    match e with
    | .mk (.seq xs) pos => .mk (.seq (xs.map member)) pos
    | _ => member e
  else if ["init", "next", "terminal"].contains key then member e
  else e

def entries (es : List ModelEntry) : List ModelEntry :=
  match receiver es with
  | none => es
  | some (owner, args) => es.map fun
    | .set k e s => .set k (value owner args k.text e) s
    | e => e

theorem source_setting {es k v s} (h : ModelEntry.set k v s ∈ entries es) :
    ∃ e, ModelEntry.set k e s ∈ es := by
  unfold entries at h
  split at h
  · exact ⟨_, h⟩
  · obtain ⟨x, mem, eq⟩ := List.mem_map.mp h
    cases x <;> cases eq
    exact ⟨_, mem⟩

private def bind (scope : F0.Modules.Scope) (params : List Ident) (args : List String) :
    Except String F0.Modules.Walker := do
  let ps := params.map (·.text)
  unless ps.length == args.length && distinct ps && ps.all (fun p =>
      p != "Self" && !builtinTypes.contains p && !scope.visible.any (·.key == p)) do
    throw "state type parameters"
  return Link.instantiating (ps.zip args) Link.depth

def items (all : List Item) : Except String (List Item) := do
  let [model] := all.filterMap (fun | .model x => some x | _ => none) | return all
  let some (owner, args) := receiver model.entries | return all
  let [st] := all.filterMap (fun
    | .struct s => if s.name.text == owner then some s else none
    | _ => none) | throw "generic state"
  let [impl] := all.filterMap (fun
    | .impl i => if i.ty.text == owner then some i else none
    | _ => none) | throw "generic state impl"
  unless names impl.tyArgs == some (impl.typeParams.map (·.text)) do throw "state impl parameters"
  let headers : List Item := all.map fun
    | .struct s => if s.name.text == owner then Item.struct { s with typeParams := [] } else .struct s
    | .impl i => if i.ty.text == owner then .impl { i with typeParams := [], tyArgs := [] } else .impl i
    | i => i
  let unit ← Link.describe ⟨"", none, ⟨headers⟩⟩ true
  let scope ← Link.scope [unit] unit
  unless args.all (fun a => builtinTypes.contains a || scope.visible.any (fun x => x.key == a && x.kind == .ty)) do
    throw "unknown state argument"
  let fields ← Link.fieldDecls scope st.fields (← bind scope st.typeParams args)
  let w ← bind scope impl.typeParams args
  let methods ← impl.items.mapM (Link.function { scope with receiver := some owner } · w)
  return headers.map fun
    | .struct s => if s.name.text == owner then .struct { s with fields } else .struct s
    | .impl i => if i.ty.text == owner then .impl { i with items := methods } else .impl i
    | i => i

/-- Find concrete type annotations and explicit record literals with the same
walk that checks bounds. A literal under a projection has no expected type. -/
private def applications : Nat → Bounds.Node → List (String × List String)
  | 0, _ => []
  | n + 1, node =>
    let rest := (Bounds.parts node).flatMap (applications n)
    match node with
    | .type (.mk (.path ⟨[x], _⟩ ts) _)
    | .expr (.mk (.struct ⟨[x], _⟩ ts ..) _) =>
      match dataArgs ts with
      | some args@(_ :: _) => (x.text, args) :: rest
      | _ => rest
    | _ => rest

/-- Resolve each written application in its own scope. Erased headers are for
name resolution only. Use the scoped linker for fields, payloads, signatures
and local annotations alike. Never pick a receiver by declaration order. -/
def instances (all : List Item) : Except String (List Item) := do
  -- Check the written headers before specialization can drop an unused declaration
  -- or replace its name with the names of its instances. Aliases share this namespace.
  let types := all.filterMap fun
    | .struct r => some (r.name.text, r.typeParams)
    | .type t => some (t.name.text, t.typeParams)
    | _ => none
  if types.all (·.2.isEmpty) then return all
  -- Spock declares derived fields as methods even on unused structs.
  -- A generic struct has no concrete receiver for that declaration.
  if all.any (fun | .struct r => !r.typeParams.isEmpty && !r.derived.isEmpty | _ => false) then
    throw "generic derived field"
  unless distinct (types.map Prod.fst) do throw "duplicate type declaration"
  for (x, ps) in types do
    if ps.isEmpty then continue
    unless distinct (ps.map (·.text)) do throw "duplicate type parameter"
    let name := unqualified x
    if builtinTypes.contains name || name == "Self" then throw "reserved generic declaration"
  let owners := all.filterMap fun
    | .struct ⟨x, ps@(_ :: _), _, _, _⟩ | .type ⟨x, ps@(_ :: _), .variant _, _⟩ =>
      some (x.text, ps.length)
    | _ => none
  if owners.isEmpty then return all
  let uses := (((all.flatMap itemNodes).flatMap (applications depth)).filter fun (x, args) =>
    lookup x owners == some args.length).eraseDups
  if uses.isEmpty then return all
  let headers := all.map fun
    | .struct r => Item.struct { r with typeParams := [] }
    | .type t => .type { t with typeParams := [] }
    | .impl i => .impl { i with typeParams := [], tyArgs := [] }
    | i => i
  let unit ← Link.describe ⟨"", none, ⟨headers⟩⟩ true
  let scope ← Link.scope [unit] unit
  let mut out : List Item := []
  for item in all do
    let some owner := (match item with
      | .struct r => some r.name.text
      | .type t => some t.name.text
      | .impl i => some i.ty.text
      | _ => none) | out := item :: out; continue
    let args := uses.filterMap fun (x, ts) => if x == owner then some ts else none
    if args.isEmpty then out := item :: out; continue
    for ts in args do
      unless ts.all (fun a => builtinTypes.contains a || scope.visible.any (fun x => x.key == a && x.kind == .ty)) do
        throw "unknown type argument"
      let key := instanceName owner ts
      match item with
      | .struct r =>
        let fields ← Link.fieldDecls scope r.fields (← bind scope r.typeParams ts)
        out := .struct { r with name := { r.name with text := key }, typeParams := [], fields } :: out
      | .type t =>
        let .variant cs := t.def_ | throw "generic type"
        let w ← bind scope t.typeParams ts
        let ctors ← cs.mapM (Link.ctorDecl scope · w)
        out := .type { t with name := { t.name with text := key }, typeParams := [], def_ := .variant ctors } :: out
      | .impl i =>
        unless i.traitPath.isNone && i.bounds.isEmpty && !i.typeParams.isEmpty &&
            names i.tyArgs == some (i.typeParams.map (·.text)) &&
            i.items.all (fun f => f.kind == .fn) do throw "generic receiver"
        -- Check self fields and methods against the original declaration.
        -- Only the resulting callable belongs to the specialized receiver.
        let w ← bind scope i.typeParams ts
        let methods ← i.items.mapM (Link.function { scope with receiver := some owner } · w)
        out := .impl { i with ty := { i.ty with text := key }, typeParams := [], tyArgs := [], items := methods } :: out
      | _ => throw "generic declaration"
  return out.reverse

end StateRoot

def declsOf (items : List Item) (es : List ModelEntry) : M (List (String × Decl)) := do
  headers items es
  unless implTargets items do throw (.frame "an impl of no type")
  let .ok items := StateRoot.items items | throw (.frame "generic state")
  -- A binder over a type parameter of the state goes over the argument, so this reads the state with its arguments.
  -- Keep the written type names for the spec isolation check, before
  -- replacing generic declarations by their concrete instances.
  SpecUse.check items es
  let .ok items := StateRoot.instances items | throw (.frame "generic data")
  let rows ← items.mapM fun
    | .struct ⟨n, [], fs, _, _⟩ => pure [(n.text, Decl.struct fs)]
    | .type ⟨n, [], .variant cs, _⟩ => pure [(n.text, Decl.variant cs)]
    | .type ⟨n, [], .atoms, s⟩ =>
      match es.filterMap fun | .atoms t xs _ => if t.text == n.text then some xs else none | _ => none with
      | [xs] => pure [(n.text, Decl.atoms (xs.map (·.text)))]
      | _ => no "atom domain" s
    | _ => pure []
  pure rows.flatten

def aliasesOf (items : List Item) : List (String × TypeExpr) :=
  items.filterMap fun | .type ⟨n, [], .alias t, _⟩ => some (n.text, t) | _ => none

/-- The prior admission path already composed a written model. Expose
validated pure methods without adding the actions of generated law models. -/
def methodItems (items : List Item) : M (List Item) := do
  if items.any (fun | .trait t => !t.laws.isEmpty | _ => false) then
    throw (.frame "unexpanded laws")
  let .ok file := pureFile ⟨items⟩ | throw (.frame "pure trait")
  return file.items

def callablesOf (action : Bool) (items : List Item) : List Callable :=
  let want := fun (f : FnItem) => match f.kind with
    | .action => action
    | .fn => !action
  -- declsOf rejects an invalid receiver before the table can be used.
  let table := if action then items else (methodItems items).toOption.getD []
  ((StateRoot.items table >>= StateRoot.instances).toOption.getD []).flatMap fun
    | .impl i => if i.traitPath.isNone && i.typeParams.isEmpty && i.tyArgs.isEmpty then
        (i.items.filter want).map (⟨i.ty.text, ·⟩) else []
    | .struct s => if !action && s.typeParams.isEmpty then
        (s.derived.filter want).map (⟨s.name.text, ·⟩) else []
    | .fn f => if want f then [⟨"", f⟩] else []
    | _ => []

/-- Names must be unambiguous. The reader never picks one of two declarations. -/
def unambiguous (env : Env) : Bool :=
  distinct (env.decls.map (·.1) ++ env.aliases.map (·.1) ++ env.genericAliases.map (·.1)) &&
  env.genericAliases.all (fun (_, ps, _) => distinct ps) &&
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
  /-- The model itself gives the value, so it can name atoms. -/
  fromModel : Bool

/-- A top-level function literal has no locals to capture. Enter it under the constant's
name so that ordinary calls use the same checks and lexical scope as a free function.
Keep any explicit annotations for comparison with the constant's declared signature. -/
def Given.function? (c : Given) : Option FnItem := do
  let .mk (.fnType ts r) _ := c.type | none
  let (params, ret, body, s) ← match c.value with
    | .mk (.closure ps body) s => some (ps, r, body, s)
    | .mk (.lambda .fn ps ret body) s => do
      guard (ps.length == ts.length)
      let params ← (ps.zip ts).mapM fun
        | (.mk (.mk (.path ⟨[x], _⟩) _) t u, expected) => some (Param.mk x (t.getD expected) u)
        | _ => none
      some (params, ret.getD r, body, s)
    | _ => none
  guard (params.length == ts.length && distinct (params.map fun | .mk x _ _ => x.text))
  return { isSpec := false, kind := .fn, name := ⟨c.name, s⟩, selfParam := none, params,
           ret, body := .mk [] body s, span := s }

/-- Rust's names_in counts even uses shadowed by a parameter. Only expression
paths and shorthand fields contribute, never a type or a pattern. -/
private def references : Nat → Bounds.Node → M (List String)
  | 0, _ => .error .fuel
  | _ + 1, .type _ => pure []
  | n + 1, node@(.expr (.mk k _)) => do
    let here := match k with
      | .path ⟨[x], _⟩ => [x.text]
      | .selfValue => ["self"]
      | .struct _ _ fields _ => fields.filterMap fun (x, v) => if v.isNone then some (bare x.text) else none
      | _ => []
    return here ++ (← (Bounds.parts node).mapM (references n)).flatten

/-- Remove constants whose dependencies are settled. A cycle cannot make progress. -/
private def acyclic : Nat → List (String × List String) → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, pending =>
    let names := pending.map (·.1)
    let rest := pending.filter fun (_, deps) => deps.any names.contains
    decide (rest.length < pending.length) && acyclic n rest

/-- Spock's `declare_consts` refuses constants that need each other, by the names in their values. A name that a
local hides counts too, so evaluation alone does not find every such cycle. -/
def orderedValues (values : List (String × Expr)) : M Unit := do
  let deps ← values.mapM fun (x, e) => do pure (x, ← references depth (.expr e))
  unless acyclic values.length deps do throw (.frame "constant cycle")

/-- The same for each file as it is written. A linker qualifies the constants of an imported file and not the locals
that hide them, so `givens` sees such a cycle only in the entry, where names stay as they are. A value that an import
gives names constants of the importing file only, so no cycle goes through two files. -/
def orderedFiles (source : Graph) : M Unit :=
  source.files.forM fun f => orderedValues (f.ast.items.filterMap fun
    | .const c => c.value.map (c.name.text, ·)
    | _ => none)

/-- A linker writes the values of the source's own constants, and what an import gives, as entries of the model.
The first keep the place of the declaration. The second are for constants of another file, and those have a
qualified name, which no source can write. Neither can name atoms: `from_model` of Spock is false for both. -/
def ofModel (c : ConstItem) (at_ : Span) : Bool := !(at_ == c.span) && !qualified c.name.text

def givens (items : List Item) (es : List ModelEntry) : M (List Given) := do
  let bound := es.zipIdx.filterMap fun
    | (.const n v s, i) => some (n.text, i, v, s)
    | _ => none
  let consts := items.filterMap fun | .const c => some c | _ => none
  unless distinct (consts.map (·.name.text)) && distinct (bound.map (·.1)) do
    throw (.frame "repeated constant")
  for (x, _) in bound do
    unless consts.any (·.name.text == x) do throw (.name x)
  let gs : List Given ← consts.mapM fun c => match bound.find? (·.1 == c.name.text), c.value with
    | some (x, i, v, s), none => pure ⟨x, i, c.ty, v, ofModel c s⟩
    | none, some v => pure ⟨c.name.text, es.length, c.ty, v, false⟩
    | some _, some _ => no "constant bound twice" c.span
    | none, none => throw (.name c.name.text)

  -- A model can bind a constant of the entry. Another file's constant has a qualified name, and `orderedFiles` has
  -- its order: beside the entry's constants, a local in its value could pass for one of them. Function constants are
  -- expanded, so with one of those every constant counts.
  let counted := if gs.any (·.function?.isSome) then gs else gs.filter (!qualified ·.name)
  orderedValues (counted.map fun g => (g.name, g.value))
  for g in gs do
    let .mk (.fnType ..) span := g.type | continue
    unless g.function?.isSome do no "function constant" span
  return gs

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
  -- A helper called in a binding is still a function from the spec.
  let p ← link { env with modelValue := false } (coreCalls budget c)
  pure (eval p budget [] c)

/-- Validate even an unused literal in the actual declaration environment.
A reference to a pending scalar defers the check to the next pass. -/
def checkFunctionConstant (env : Env) (g : Given) : M Unit := do
  let .mk (.fnType ts r) _ := g.type | throw (.frame "function constant")
  let some f := g.function? | throw (.frame "function constant")
  if (callable env.funcs "" g.name).isSome || (callable env.acts "" g.name).isSome then
    throw (.frame "ambiguous declaration")
  let actual := f.params.map fun | .mk _ t _ => t
  for (a, b) in (f.ret :: actual).zip (r :: ts) do
    unless sameTy depth (← typeOf env depth a) (← typeOf env depth b) do
      no "function constant signature" f.span
  let _ ← compileFn env ⟨"", f⟩
  pure ()

/-- One pass over the waiting constants. A constant that names another waiting one waits. -/
def constPass (env : Env) : List Given → List Given → Load (Env × List Given)
  | [], later => pure (env, later.reverse)
  | g :: rest, later =>
    if g.function?.isSome then
      match checkFunctionConstant env g with
      | .ok _ => constPass env rest later
      | .error (.name _) => constPass env rest (g :: later)
      | .error why => .gap why
    else
    let step : M (Ty × Res V) := do
      let t ← typeOf env depth g.type
      pure (t, ← closed { env with modelValue := g.fromModel } t g.value)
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

/-- A call in a range type is evaluated like an integer constant, with no
locals from the function that contains the type. A fault is a loading gap. -/
def withBoundCalls (env : Env) : Env :=
  { env with boundCall := fun decls e => do
      match ← closed { env with decls } .int e with
      | .ok (.int n) => pure n
      | .ok _ => throw (.frame "range bound type")
      | .fault => throw (.frame "range bound fault")
      | .gap why => throw why }

def constants : Nat → Env → List Given → Load Env
  | _, env, [] => pure (withBoundCalls env)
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
    -- Rust counts the state once, whether written as self or a named parameter.
    match f.params with
    | [] =>
      unless f.selfParam.isSome == (owner != "") do throw (.frame "predicate signature")
    | [.mk _ t _] =>
      unless owner != "" && f.selfParam.isNone do throw (.frame "predicate signature")
      let some d := declAt env owner | throw (.name owner)
      unless sameTy depth (← typeOf { env with owner } depth t) (.data d) do
        throw (.frame "predicate signature")
    | _ => throw (.frame "predicate signature")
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

/-- Can the loader read each of `items`? They are the selected model's. The order of the constants and the uses of a
pure trait are checked in `source`, which still has the files and the other models as they are written. -/
def readableItems (source : Graph) (items : List Item) : M Unit := do
  orderedFiles source
  match SourceSem.itemsRead items with
  | .gap _ => do
    let files := source.files.map (·.ast.items)
    if let .error why := files.forM (pureUses (files.flatMap pureNames)) then throw (.frame why)
    ofRes (SourceSem.itemsRead (← methodItems items))
  | result => ofRes result

def listAt (es : List ModelEntry) (key : String) : M (List Expr) :=
  match SourceSem.settingAt es key with
  | none => pure []
  | some (_, v@(.mk (.path _) _), _) => pure [v]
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

/-- A hash selects a bucket only. Membership still compares the full values. -/
private def startHash : V → UInt64
  | .bool b => hash b
  | .int z => hash z
  | .con tag args => args.foldl (fun h v => mixHash h (startHash v)) (hash tag)
  | .list xs => xs.foldl (fun h v => mixHash h (startHash v)) 7

private abbrev Buckets (n : Nat) := Vector (List V) (n + 1)

private def bucket (n : Nat) (v : V) : Fin (n + 1) :=
  ⟨(startHash v).toNat % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def seenBefore {n} (seen : Buckets n) (v : V) : Bool :=
  mem v seen[(bucket n v).val]

private def remember {n} (seen : Buckets n) (v : V) : Buckets n :=
  let i := bucket n v
  seen.set i.val (v :: seen[i.val])

private theorem remember_seen {n} (seen : Buckets n) (v w : V) :
    seenBefore (remember seen v) w = (seenBefore seen w || v.same w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [seenBefore, remember, Vector.getElem_set, Bool.or_eq_true, mem_iff, same_iff]
  split
  · rename_i same
    simp [same, eq_comm, or_comm]
  · have h : v ≠ w := by rintro rfl; contradiction
    simp [h]

/-- Keep first occurrences in input order, including when distinct starts collide. -/
private def compactFast (vs : List V) : List V :=
  if rising vs then vs else go vs (Vector.replicate (vs.length + 1) []) []
where
  go {n : Nat} : List V → Buckets n → List V → List V
    | [], _, acc => acc.reverse
    | v :: rest, seen, acc =>
      if seenBefore seen v then go rest seen acc
      else go rest (remember seen v) (v :: acc)

private theorem compactFast_go {n} (vs : List V) (seen : Buckets n) (acc : List V) :
    compactFast.go vs seen acc = acc.reverse ++ (dedup vs).filter (fun w => !seenBefore seen w) := by
  induction vs generalizing seen acc with
  | nil => simp [compactFast.go, dedup]
  | cons v vs ih =>
    have keep : (fun w => !seenBefore (remember seen v) w) =
        (fun w => !seenBefore seen w && !v.same w) := by
      funext w
      simp [remember_seen]
    rw [compactFast.go, dedup, List.filter_cons, List.filter_filter]
    cases h : seenBefore seen v
    · simp [ih, keep]
    · have skip : (fun w => !seenBefore seen w && !v.same w) = (fun w => !seenBefore seen w) := by
        funext w
        by_cases e : v.same w = true
        · rw [← same_iff.mp e, h]; simp
        · simp [e]
      simp [ih, skip]

@[csimp] private theorem compact_eq_compactFast : compact = compactFast := by
  funext vs
  have empty : (dedup vs).filter
      (fun w => !seenBefore (Vector.replicate (vs.length + 1) []) w) = dedup vs :=
    List.filter_eq_self.mpr (by simp [seenBefore, mem])
  simp only [compact, compactFast, compactFast_go, empty, List.reverse_nil, List.nil_append]

/-- Every reader starts with the same callable signatures and derived fields. -/
def initialEnv (items : List Item) (gs : List Given) (ds : List (String × Decl)) : Env :=
  { decls := ds
    aliases := aliasesOf items
    genericAliases := items.filterMap fun
      | .type ⟨n, ps@(_ :: _), .alias t, _⟩ => some (n.text, ps.map (·.text), t)
      | _ => none
    waiting := gs.map (·.name)
    funcs := callablesOf false items ++ gs.filterMap fun g => g.function?.map fun f =>
      ⟨"", { f with name := { f.name with text := constantFnName g.name } }⟩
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
  StateRoot.entries (model.entries.filter fun | .refines .. => false | _ => true)

/-- A `test` tells a driver how to run a model against an implementation. It is no declaration that a
model could use, and no setting of one. -/
def isTest : Item → Bool
  | .test _ => true
  | _ => false

private def namedState (env : Env) (owner : String) (f : FnItem) : Bool :=
  match f.selfParam, f.params, declAt env owner with
  | none, [.mk _ t _], some d =>
    (typeOf { env with owner } depth t).toOption.any (sameTy depth (.data d))
  | _, _, _ => false

/-- The next action takes the state once, either as self or as its sole
named parameter. The compiler binds either form at the same position. -/
def stateAction (env : Env) (es : List ModelEntry) (key : String) : Load (String × Nat × Bool) :=
  Load.of <| do
    let some (e, _) := SourceSem.setting es key | throw (.frame key)
    let some (o, a) := SourceSem.pair e | throw (.frame key)
    let some (i, f) := callable env.acts o.text a.text | throw (.name a.text)
    let named := key == "next" && namedState env o.text f
    unless f.params.isEmpty || named do throw (.frame "action signature")
    pure (o.text, i, f.selfParam.isSome || named)

/-- Load a model, and compile further predicates of its state into the same function table. The
result gives their indices in order. `extra` has the constraints a model lists, by kind and name. -/
def loadWith (plan : Loading.Plan) (m : String) (extra : List (FilterKind × String)) :
    Load (Program × List Nat) := do
  let (_, all) ← Load.of (ofRes (SourceSem.entryItems plan.view.graph))
  -- The plan keeps every item, so a claim is still about the graph as written.
  let items := all.filter (!isTest ·)
  Load.of (readableItems plan.source items)
  let model ← Load.of (ofRes (SourceSem.selectModel m items))
  let es := entriesOf model
  Load.of (ofRes (SourceSem.entriesRead (es.filter (!isTerminal ·))))
  let (gs, env) ← environment items es
  let defs ← Load.of (defsOf env)
  constBounds defs gs env.consts
  let (owner, init, false) ← stateAction env es "init" | .gap (.frame "init signature")
  let (owner', next, true) ← stateAction env es "next" | .gap (.frame "next signature")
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
    linkModel env ([(true, init), (true, next)] ++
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
