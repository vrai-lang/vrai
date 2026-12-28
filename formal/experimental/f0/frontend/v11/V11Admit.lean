import Canonical
import V11Link
import V11Elab

/-!
# Admission

What v1.0 admits, `admit` admits with the same plan. It also admits a model for which v1.0 refuses
only a setting that no safety claim reads:

- an excluded setting with an empty list, as in `step_properties = []`;
- `fairness` of any shape, which v1.0 reads in two shapes only;
- `rankings`, which guide a liveness proof, and the trace settings `hidden`, `inputs`, `environment` and `log`;
- property functions, including free functions and requests for fairness, or inline formulas, singly or in a list.
  The temporal readers decide each occurrence separately. A request for fairness is never an assumption;
- test expectations, including `property` and `property(f)`. These say what a test run should find.
  They remain omissions of the claim.

Their values are not read, and each is listed among the omissions of the claim, an empty list too.
`terminal` is no omission. It stays in the graph, and `loadWith` reads it like `deadlock`.
`refines = []` is none either. It stays among the checked entries at its place, and it asks for nothing.
Everything else passes the v1.0 composition and validator, which are used unchanged, and the linker
of `V11Link`, which asks the v1.0 linker first. One linking decision gives the flat graph and the
refinement targets.
-/

/-!
# First-order pure traits and finite law models

The operation checks below are shared by handlers and pure traits. The law
expansion follows spock_types/src/pure.rs and Surface.Pure. The executable
surface rewrite uses hash collections, which the kernel cannot reduce.
-/

namespace F0.V11.Handle
open Surface

abbrev Check := Except String

def ensure (ok : Bool) (why : String) : Check Unit := if ok then .ok () else .error why

def texts (p : Path) : List String := p.segments.map (·.text)

def deep : Nat := depth

/-! ## Conformance -/

/-- A bound of a range type, as written. -/
def sameBound : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .mk a _, .mk b _ => match a, b with
    | .int x, .int y => decide (x = y)
    | .path p, .path q => texts p == texts q
    | .unary o a, .unary o' b => o == o' && sameBound n a b
    | .binary o a b, .binary o' a' b' => o == o' && sameBound n a a' && sameBound n b b'
    | _, _ => false

/-- The same type as written, where `self` spells `Self` on either side. -/
def sameType (self : String) : Nat → TypeExpr → TypeExpr → Bool
  | 0, _, _ => false
  | n + 1, .mk a _, .mk b _ =>
    let spell := fun (p : Path) => (texts p).map fun x => if x == "Self" then self else x
    let all := fun (xs ys : List TypeExpr) =>
      xs.length == ys.length && (xs.zip ys).all fun (x, y) => sameType self n x y
    match a, b with
    | .path p xs, .path q ys => spell p == spell q && all xs ys
    | .tuple xs, .tuple ys => all xs ys
    | .range a b i, .range a' b' j => i == j && sameBound n a a' && sameBound n b b'
    | _, _ => false

def paramType : Param → TypeExpr
  | .mk _ t _ => t
def paramName : Param → String
  | .mk x _ _ => x.text

/-- The handler has the operation as the effect declares it. -/
def implements (handler : String) (m : TraitMethod) (f : FnItem) : Bool :=
  f.isSpec == m.isSpec && f.typeParams.isEmpty && f.kind == m.kind &&
  f.selfParam.map (·.mode) == m.selfParam.map (·.mode) &&
  f.params.length == m.params.length &&
  (f.params.zip m.params).all (fun (a, b) => sameType handler deep (paramType a) (paramType b)) &&
  sameType handler deep f.ret m.ret

def conforms (t : TraitItem) (i : ImplItem) : Check Unit := do
  let what := s!"impl {t.name.text} for {i.ty.text}"
  ensure (i.typeParams.isEmpty && i.bounds.isEmpty && i.traitArgs.isEmpty && i.tyArgs.isEmpty) s!"generic {what}"
  -- Only effects admit private helpers. The client and commit checks still
  -- look up operations in the declaration, never in this implementation.
  ensure (distinct (i.items.map (·.name.text)) &&
    (t.keyword == .effect || i.items.length == t.items.length)) s!"{what}: other operations"
  for m in t.items do
    let some f := i.items.find? (·.name.text == m.name.text) | throw s!"{what}: no {m.name.text}"
    ensure (implements i.ty.text m f) s!"{what}: signature of {m.name.text}"

end F0.V11.Handle

namespace F0.V11.Laws
open Surface

def ident (text : String) (span : Span) : Ident := { text, span }
def path1 (i : Ident) : Path := { segments := [i], span := i.span }
def ex (k : ExprKind) (span : Span) : Expr := .mk k span
def block (tail : Expr) : Block := match tail with | .mk _ sp => .mk [] tail sp
def tyPath (i : Ident) (span : Span) : TypeExpr := .mk (.path (path1 i) []) span
def patPath (i : Ident) : Pattern := .mk (.path (path1 i)) i.span
def exPath (i : Ident) : Expr := ex (.path (path1 i)) i.span
def paramName : Param → Ident | .mk n _ _ => n

/-- The same spelling as Pure.identText, with a structural trailing trim
so the kernel can compute the name of a generated law. -/
def lawIdent (text : String) : String :=
  let cs := text.toList.foldl (fun acc c =>
    if c.isAlphanum then c :: acc
    else if acc.isEmpty || acc.head? == some '_' then acc else '_' :: acc) []
  String.ofList ((cs.dropWhile (· == '_')).reverse)

def lawLimit : Nat := 1000000

/-- An atom type can occur inside a field. Only the selected model supplies its size. -/
abbrev DomainSize := List ModelEntry → Option Nat

structure Case where
  ctor : String
  law : FnItem
  inst : TypeExpr
  size : DomainSize

/-- Rust's pure trait expansion counts products of fields and sums over constructors
before generating any states. Only eligibility matters above the input limit. -/
def domain (items : List Item) : Nat → TypeExpr → Except String DomainSize
  | 0, _ => throw "law domain depth"
  | n + 1, .mk ty _ => do
    let product : List TypeExpr → Except String DomainSize := fun ts => do
      let widths ← ts.mapM (domain items n)
      return fun es => do
        let sizes ← widths.mapM (· es)
        return sizes.foldl (fun a b => min (lawLimit + 1) (a * b)) 1
    if let .tuple ts := ty then return ← product ts
    let .path ⟨[x], _⟩ [] := ty | throw "law domain"
    if x.text == "Bool" then return fun _ => some 2
    let [decl] := items.filter (fun
      | .type t => t.name.text == x.text
      | .struct s => s.name.text == x.text
      | _ => false) | throw "law domain"
    match decl with
    | .type ⟨_, [], .atoms, _⟩ => return fun es => es.findSome? fun
        | .atoms t xs _ => if t.text == x.text then some xs.length else none
        | _ => none
    | .struct ⟨_, [], fs, _, _⟩ => product (fs.map (·.ty))
    | .type ⟨_, [], .variant cs, _⟩ =>
      let cases ← cs.mapM fun c => product (match c.payload with
        | .none => []
        | .positional ts => ts
        | .named fs => fs.map (·.ty))
      return fun es => do
        let sizes ← cases.mapM (· es)
        return min (lawLimit + 1) sizes.sum
    | _ => throw "law domain"

def lawPrefix : String := "__law_"

def method (law : FnItem) (selfTy : TypeExpr) : Except String FnItem := do
  let .mk first _ span :: rest := law.params | throw "law receiver"
  unless law.params.all (fun
      | .mk _ (.mk (.path ⟨[x], _⟩ []) _) _ => x.text == "Self"
      | _ => false) && distinct (law.params.map Handle.paramName) do throw "law parameters"
  let params := rest.map fun | .mk n _ sp => Param.mk n selfTy sp
  let .mk stmts tail bsp := law.body
  let bind := Stmt.let_ (patPath first) none (ex .selfValue first.span) span
  return { isSpec := false, kind := .fn, name := ident (lawPrefix ++ law.name.text) law.name.span,
           selfParam := some { mode := .move, span := law.span }, params, ret := law.ret,
           body := .mk (bind :: stmts) tail bsp, span := law.span }

/-- A model's atoms, constants and type bindings, its bases' first. -/
def bindings (m : ModelItem) (file : File) : List ModelEntry := Id.run do
  let mut chain := [m]
  let mut cur := m
  for _ in [0:file.items.length] do
    let some base := cur.base | break
    let some b := file.items.findSome? (fun | .model b => if b.name.text == base.text then some b else none | _ => none)
      | break
    if chain.any (·.name.text == b.name.text) then break
    chain := chain ++ [b]
    cur := b
  let key : ModelEntry → String
    | .atoms ty _ _ => s!"type {ty.text}"
    | .type ty _ _ _ => s!"type {String.intercalate "::" (Handle.texts ty)}"
    | .const n _ _ => s!"const {n.text}"
    | _ => ""
  let mut out : Array ModelEntry := #[]
  for model in chain.reverse do
    for e in model.entries do
      let k := key e
      if k.isEmpty then continue
      out := out.filter (key · != k)
      out := out.push e
  return out.toList

/-! ## The laws model -/

def eligible (es : List ModelEntry) (c : Case) : Bool := Id.run do
  let some n := c.size es | return false
  -- Stop multiplication as soon as Rust's law input limit is exceeded.
  let mut count := 1
  for _ in c.law.params do
    count := count * n
    if count > lawLimit then return false
  return true

/-- The names of the generated state type and its one field's variant type. -/
def stateName : String := "Laws"
def caseName : String := "Laws__Case"

/-- The items that check the laws: the state type, its impl, and one model per model of the file
that has a (law, instance) with few enough inputs. -/
def lawItems (file : File) (cases : Array Case) (models : List ModelItem) : List Item := Id.run do
  let some first := cases[0]? | return []
  let span := first.law.span
  let st := ident stateName span
  let stTy := tyPath st span
  let case_ := ident caseName span
  let caseTy := tyPath case_ span
  let caseField := ident "case" span
  let wrap := fun (e : Expr) => match e with
    | .mk _ s => ex (.struct (path1 st) [] [(caseField, some e)] none) s
  let ctors := cases.toList.map fun c =>
    ({ name := ident c.ctor c.law.span, payload := .positional (List.replicate c.law.params.length c.inst),
       span := c.law.span } : CtorDecl)
  let tyItem := Item.type { name := case_, typeParams := [], def_ := .variant ctors, span }
  let stItem := Item.struct { name := st, typeParams := [], fields := [{ name := caseField, ty := caseTy, span }],
                              derived := [], span }
  -- `any a: T, b: T { Laws { case: Crdt_commutative_T(a, b) } }`, one per case.
  let arms := cases.map fun c =>
    let s := c.law.span
    let names := c.law.params.map paramName
    let binders := names.map fun n => Binder.mk (patPath n) (.type c.inst) s
    let args := names.map fun n => Arg.mk none (exPath n)
    let call := ex (.call (ex (.path (path1 (ident c.ctor s))) s) args) s
    ex (.any binders (.block (block (wrap call)))) s
  let next : FnItem :=
    { isSpec := false, kind := .action, name := ident "next" span, selfParam := some { mode := .move, span := span },
      params := [], ret := stTy, body := block (ex .selfValue span), span := span }
  let boolTy := tyPath (ident "Bool" span) span
  let mut fns : Array FnItem := #[next]
  for c in cases do
    let s := c.law.span
    let names := c.law.params.map paramName
    let pat := Pattern.mk (.positional (path1 (ident c.ctor s)) (names.map patPath)) s
    let receiver :: rest := names | return []
    let call := ex (.method (exPath receiver) (ident (lawPrefix ++ c.law.name.text) c.law.name.span)
      (rest.map fun n => Arg.mk none (exPath n))) s
    let arms := [Arm.mk pat call s] ++ (if cases.size > 1 then [Arm.mk (.mk .wild s) (ex (.bool true) s) s] else [])
    let scrutinee := ex (.field (ex .selfValue s) caseField) s
    let f : FnItem :=
      { isSpec := false, kind := .fn, name := ident c.ctor c.law.name.span,
        selfParam := some { mode := .move, span := s }, params := [], ret := boolTy,
        body := block (ex (.match_ scrutinee arms) s), span := s }
    fns := fns.push f
  let fnPath := fun (name : String) => ex (.path { segments := [st, ident name span], span }) span
  let mut lawsModels : Array Item := #[]
  for m in models do
    let entries := bindings m file
    let lawsName := s!"{m.name.text}_laws"
    let keep := (cases.toList.zip arms.toList).filter fun (c, _) => eligible entries c
    if keep.isEmpty then continue
    let initName := s!"init_{m.name.text}"
    let f : FnItem :=
      { isSpec := false, kind := .action, name := ident initName m.name.span, selfParam := none,
        params := [], ret := stTy, body := block (ex (.any [] (.arms (keep.map Prod.snd))) span), span := span }
    fns := fns.push f
    let at_ := m.name.span
    let entries := entries ++ [
      .set (ident "init" at_) (fnPath initName) at_,
      .set (ident "next" at_) (fnPath "next") at_,
      .set (ident "invariants" at_) (ex (.seq (keep.map fun (c, _) => fnPath c.ctor)) at_) at_]
    lawsModels := lawsModels.push (.model { name := ident lawsName at_, base := none, entries, span := m.span })
  let implItem := Item.impl { typeParams := [], bounds := [], traitPath := none, traitArgs := [], ty := st,
                              tyArgs := [], items := fns.toList, span }
  return [tyItem, stItem, implItem] ++ lawsModels.toList

end F0.V11.Laws

namespace F0.V11
open Surface

/-- Use the same concrete signatures as effect handlers. For a trait with
laws, a single receiver makes the order independent of type occurrence.
Multiple traits follow Rust's name order, and laws keep declaration order. -/
def pureFile (file : File) : Except String File := do
  let traits := file.items.filterMap fun | .trait t => some (t.name.text, t) | _ => none
  if traits.isEmpty then return file
  unless distinct (traits.map Prod.fst) && traits.all (fun (_, t) =>
      t.keyword == .trait && t.typeParams.isEmpty && !t.items.isEmpty &&
      distinct (t.items.map (·.name.text)) && t.items.all (fun f =>
        f.kind == .fn && f.selfParam.all (·.mode == .move))) do throw "pure trait declaration"
  let mut heads := []
  let mut groups : List (String × List Laws.Case) := []
  let mut kept : List Item := []
  for item in file.items do
    if let .trait _ := item then continue
    if let .model m := item then
      if m.entries.any (fun
        | .type p .. => (traits.lookup (String.intercalate "::" (Handle.texts p))).isSome
        | _ => false) then throw "bound pure trait"
    let .impl i := item | kept := item :: kept; continue
    unless i.bounds.isEmpty do throw "bounded implementation"
    let some tr := i.traitPath | kept := item :: kept; continue
    let [name] := tr.segments | throw "nonlocal trait"
    let some decl := traits.lookup name.text | throw "unknown trait"
    let head := (name.text, i.ty.text)
    if heads.contains head then throw "duplicate trait implementation"
    heads := head :: heads
    Handle.conforms decl i
    let inst := Laws.tyPath i.ty i.ty.span
    if !decl.laws.isEmpty then
      if (groups.lookup name.text).isSome then throw "multiple law receivers"
      -- As in pure.rs, depths 0 through 32 are eligible.
      let size ← Laws.domain file.items 33 inst
      let cases := decl.laws.map fun law =>
        let ctor := s!"{name.text}_{law.name.text}_{Laws.lawIdent i.ty.text}"
        Laws.Case.mk ctor law inst size
      groups := (name.text, cases) :: groups
    let laws ← decl.laws.mapM (Laws.method · inst)
    kept := .impl { i with items := i.items ++ laws, traitPath := none } :: kept
  let cases := (groups.mergeSort (fun a b => a.1 <= b.1)).flatMap Prod.snd
  if cases.isEmpty then return ⟨kept.reverse⟩
  unless distinct (cases.map (·.ctor)) do throw "ambiguous law case"
  let models := file.items.filterMap fun | .model m => some m | _ => none
  if models.any (fun m => models.any (·.name.text == m.name.text ++ "_laws")) then
    throw "law model collision"
  return ⟨kept.reverse ++ Laws.lawItems file cases.toArray models⟩

end F0.V11

namespace F0.V11
open Surface SourceSem Frontend Loading

def sets (keys : List String) : ModelEntry → Bool
  | .set k _ _ => keys.contains k.text
  | _ => false

def isTerminal : ModelEntry → Bool := sets ["terminal"]

/-- A setting that the outcome does not cover. -/
def omits (e : ModelEntry) : Bool :=
  excluded e || sets ["rankings", "hidden", "inputs", "environment", "log"] e

/-- Only the trace checker calls the log decoder. Its setting must be a path, never a list. -/
def unread (e : ModelEntry) : Bool :=
  match e with
  | .set k v _ =>
    if k.text == "log" then (v matches .mk (.path _) _)
    else sets ["fairness", "rankings", "hidden", "inputs", "environment"] e ||
      (omits e && (v matches .mk (.seq []) _))
  | _ => false

/-- What a test run is expected to find. -/
inductive Expectation where
  | ok | deadlock | emptyInit
  deriving DecidableEq, Repr

/-- The value of an `expect` that is a bare word of the three. Property expectations are checked together with the properties. -/
def expectationOf : ModelEntry → Option Expectation
  | .set k v _ => if k.text != "expect" then none else match SourceSem.bare v with
    | some x => if x.text == "ok" then some .ok else if x.text == "deadlock" then some .deadlock
        else if x.text == "empty_init" then some .emptyInit else none
    | none => none
  | _ => none

/-- `deadlock = false`. -/
def deadlockOff : ModelEntry → Bool
  | .set k (.mk (.bool b) _) _ => k.text == "deadlock" && !b
  | _ => false

/-- The test expectation of a model, with its place. The model sets `expect` once. A second one stays with the
validator, which refuses it, and so does `expect = deadlock` in a model that does not check for one. -/
def testExpectation (es : List ModelEntry) : Option (Nat × Expectation) :=
  match es.zipIdx.filter (sets ["expect"] ·.1) with
  | [(e, i)] => (expectationOf e).bind fun x =>
      if x == .deadlock && es.any deadlockOff then none else some (i, x)
  | _ => none

/-- What the v1.0 validator still judges, in a model with entries `es`. -/
def judged (es : List ModelEntry) (e : ModelEntry) : Bool :=
  !unread e && !isTerminal e && !((testExpectation es).isSome && sets ["expect"] e) &&
    match e with | .refines .. => false | _ => true

def parts (es : List ModelEntry) : Metadata :=
  ⟨es.zipIdx.filter (!omits ·.1), es.zipIdx.filter (omits ·.1)⟩

/-- `base` with only the settings among `es` that are read. -/
def viewOf (base : Graph) (m : String) (es : List ModelEntry) : Graph :=
  if es.any omits then replaceEntries base m (es.filter (!omits ·)) else base

/-- A bare property path must name a parameterless formula function. In particular, a predicate
alone is never a property. The declaration is looked up in the linked unit. -/
private def formulaPath (items : List Item) (p : Path) : Bool :=
  let found : Option FnItem := match p.segments with
    | [n] =>
      let fs := items.filterMap fun
        | .fn f => if f.name.text == n.text then some f else none
        | _ => none
      match fs with
      | [f] => some f
      | _ => none
    | [o, n] => (methodAt items o.text n.text).toOption
    | _ => none
  found.any fun f =>
    !f.isSpec && f.kind == .fn && f.typeParams.isEmpty && f.selfParam.isNone && f.params.isEmpty &&
    (typeName? f.ret).any (fun name => name == "Temporal" || name == "Fairness") &&
    (f.body matches Surface.Block.mk [] _ _)

/-- The entries of a list. Rust takes an expression that is no list as a list of one. -/
def listOf : Expr → List Expr
  | .mk (.seq xs) _ => xs
  | e => [e]

/-- A named property must resolve to a formula. A function literal is an initial predicate.
Repeated references have different positions. The plan keeps every occurrence, even an open one. -/
private def propertyEntry (items : List Item) : Expr → Bool
  | .mk (.path p) _ => formulaPath items p
  | .mk (.lambda .fn [_] ..) _ | .mk (.closure [_] _) _
  | .mk (.call ..) _ | .mk (.quant ..) _ | .mk (.within ..) _ | .mk (.unary .not _) _
  | .mk (.binary .and ..) _ | .mk (.binary .or ..) _ | .mk (.binary .implies ..) _ => true
  | _ => false

/-- Match a test expectation against the whole linked path of a listed predicate
or property. Its declaration is still checked with the rest of the list. -/
private def expectsListed (kind : String) (xs : List Expr) : ModelEntry → Bool
  | .set k e _ => k.text == "expect" && match e with
    | .mk (.call c [.mk none (.mk (.path p) _)]) _ =>
      (SourceSem.bare c).any (·.text == kind) && xs.any fun
        | .mk (.path q) _ => p.segments.map (·.text) == q.segments.map (·.text)
        | _ => false
    | _ => !xs.isEmpty && (SourceSem.bare e).any (·.text == kind)
  | _ => false

private def validateSettings (items : List Item) (es : List ModelEntry) : Except String Unit := do
  -- The shared validator expects lists, including when resolving a named expectation.
  -- Keep the original expressions and positions in the plan.
  let es := es.map fun entry => match entry with
    | .set k v@(.mk (.path _) span) pos =>
      if sets ["invariants", "step_properties", "inductive"] entry then
        ModelEntry.set k (.mk (.seq [v]) span) pos
      else entry
    | _ => entry
  -- As in Lowerer::expect_setting, a bare invariant can refer to an implicit
  -- range check. A bare step_property requires an explicit step predicate.
  let es := match es.filter (sets ["expect"]) with
    | [e@(.set _ value _)] =>
      -- Rust checks membership in either list. Leave the predicate in place for
      -- the loader, which accepts a named state parameter as well as self.
      let listed := ["invariants", "inductive"].any fun key =>
        (SourceSem.setting es key).any fun (v, _) => expectsListed "invariant" (listOf v) e
      let supported := (SourceSem.bare value).any fun word =>
        word.text == "invariant" || (word.text == "step_property" &&
          (SourceSem.setting es "step_properties").any fun (v, _) => !(listOf v).isEmpty)
      if listed || supported then es.filter (!sets ["expect"] ·) else es
    | _ => es
  match validate items es with
  | .ok _ => return ()
  | .error why =>
    let [.set _ v _] := es.filter (sets ["properties"]) | throw why
    let xs := listOf v
    unless xs.all (propertyEntry items) do throw why
    let rest := es.filter (!sets ["properties"] ·)
    match rest.filter (sets ["expect"]) with
    | [e] => if expectsListed "property" xs e then validate items (rest.filter (!sets ["expect"] ·))
             else validate items rest
    | _ => validate items rest

/-- The plan of a model with entries `es`, of which the loader reads those in `rest` from `base`.
Every position is the canonical one. -/
def planOf (g : Graph) (linked : Link.Linked) (flat : Graph) (m : String) (items : List Item) (es : List ModelEntry)
    (base : Graph) (rest : List ModelEntry) : Except String Plan := do
  let refs := es.zipIdx.filterMap fun
    | (.refines rs _, i) => some (rs, i)
    | _ => none
  let pending ← match refs with
    | [] => pure []
    | [(rs, i)] => do
      if rs.any (fun r => r.spec.segments.isEmpty || r.map.segments.isEmpty) then throw "empty refinement"
      let .ok r := linked.result g m | throw "refinement link"
      rs.mapM (obligation items r.specs (← endpoints items es) i)
    | _ => throw "duplicate refinement setting"
  validateSettings items (rest.filter (judged es))
  return ⟨g, flat, ⟨viewOf base m rest, parts es⟩, pending⟩

/-- The dump indexes generated models but carries the parser's original
declarations. Recompute the complete index before selecting a generated law
model. The plan retains the original graph as its source. -/
def selectLaws (g : Graph) (m : String) (why : String) : Except String Graph := do
  let [f] := g.files | throw why
  unless f.path == g.entry && f.ast.items.any (fun | .trait t => !t.laws.isEmpty | _ => false) do
    throw why
  if f.ast.items.any (fun | .model x => x.name.text == m | .use .. | .spec .. => true | _ => false) then
    throw why
  let ast ← pureFile f.ast
  let names := ast.items.filterMap fun | .model x => some x.name.text | _ => none
  unless names == g.models do throw "law model index"
  Integrated.models { g with files := [{ f with ast }] } m

/-- Keep every successful ordinary selection. -/
def selectedGraph (g : Graph) (m : String) (linked : Link.Linked) : Except String Graph :=
  match Integrated.models linked.graph m with
  | .ok flat => .ok flat
  | .error why => selectLaws g m why

/-- What the linker decided, the composed graph, its items, and the entries of model `m`. -/
def canonical (g : Graph) (m : String) :
    Except String (Link.Linked × Graph × List Item × List ModelEntry) := do
  let linked ← Link.link g m
  let flat ← selectedGraph g m linked
  let .ok (_, items) := entryItems flat | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  return (linked, flat, items, model.entries)

/-- Models without constraints, which the validator refuses. -/
def admit (g : Graph) (m : String) : Except String Plan :=
  match Loading.prepare g m with
  | .ok p => .ok p
  | .error _ => do
    let (linked, flat, items, es) ← canonical g m
    planOf g linked flat m items es flat es

theorem admit_prior {g m p} (h : Loading.prepare g m = .ok p) : admit g m = .ok p := by
  simp only [admit, h]

/-! ## What a plan says of its source -/

theorem prior_source {g m p} (h : Loading.prepare g m = .ok p) : p.source = g := by
  unfold Loading.prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first | contradiction | (cases h; rfl) | split at h

/-- Nothing is lost between the entries and the omissions. -/
theorem planOf_shape {g linked flat m items es base rest p}
    (h : planOf g linked flat m items es base rest = .ok p) :
    p.source = g ∧ p.canonical = flat ∧ p.view = ⟨viewOf base m rest, parts es⟩ := by
  unfold planOf at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first | contradiction | (cases h; exact ⟨rfl, rfl, rfl⟩) | split at h

theorem admit_source {g m p} (h : admit g m = .ok p) : p.source = g := by
  unfold admit at h
  split at h
  · cases h
    exact prior_source (by assumption)
  · simp only [Bind.bind, Except.bind] at h
    split at h <;> try contradiction
    exact (planOf_shape h).1

theorem parts_omits {es : List ModelEntry} (h : (parts es).excluded = []) :
    es.any omits = false := by
  simp only [parts, List.filter_eq_nil_iff] at h
  rw [List.any_eq_false]
  intro e he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact h (e, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)

/-- With nothing omitted, the loader reads the graph as it stands. -/
theorem viewOf_whole {base m es} (h : es.any omits = false) : viewOf base m es = base := by
  simp [viewOf, h]

/-- Each entry is either read or listed, never both and never neither. -/
theorem accounted (es : List ModelEntry) (x : ModelEntry × Nat) :
    x ∈ es.zipIdx ↔ x ∈ (parts es).checked ∨ x ∈ (parts es).excluded := by
  cases h : omits x.1 <;> simp [parts, h]

end F0.V11
