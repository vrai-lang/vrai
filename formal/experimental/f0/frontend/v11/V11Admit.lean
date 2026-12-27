import Canonical
import V11Link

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

/-- What the linker decided, the composed graph, its items, and the entries of model `m`. -/
def canonical (g : Graph) (m : String) :
    Except String (Link.Linked × Graph × List Item × List ModelEntry) := do
  let linked ← Link.link g m
  let flat ← Integrated.models linked.graph m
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
