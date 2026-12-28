import V11System

/-!
# Models with constraints

`readC` reads every model that `read` does, and those that set `constraints`, `step_constraints` or
both. A constraint cuts the search. It must not hide a failure, so `Context.Filtered` asks for more
than safety of the admitted states: a state that a constraint excludes must still satisfy the
invariants, and deadlock is judged before constraints apply. Both kinds of model run on one
`Program` and one evaluator. Without constraints, `SafeC` is `Safe` and `ViolationC` is
`Violation`.

A step constraint judges a step, given as its source and its target. The state constraints are asked
about the target first, whichever setting the source writes first.

This file is a part of the statement. What checks a certificate is in `V11ConstrainCert`, and
nothing here may import it or `V11Replay`.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Reading the setting -/

def isFilter : ModelEntry → Bool
  | .set k .. => k.text == "constraints" || k.text == "step_constraints"
  | _ => false

/-- The graph without the constraints of model `m`. Nothing else changes. -/
def strip (g : Graph) (m : String) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model x => .model (if x.name.text == m then
          { x with entries := x.entries.filter (!isFilter ·) } else x)
      | x => x } } }

/-- One listed constraint: its kind, the position of the setting, and the method it names. -/
structure Filter where
  kind : FilterKind
  position : Nat
  name : String

/-- The key that sets constraints of this kind. -/
def FilterKind.key : FilterKind → String
  | .state => "constraints"
  | .step => "step_constraints"

/-- How a claim names the setting: its key and its position. -/
def Filter.setting (f : Filter) : String × Nat := (f.kind.key, f.position)

/-- `Loading.methodAt` for a method with one parameter. The loader checks the parameter's type. -/
def stepAt (items : List Item) (owner name : String) : Except String FnItem := do
  let [f] := items.flatMap (fun
    | .impl i => if i.ty.text == owner && i.traitPath.isNone && i.typeParams.isEmpty &&
        i.tyArgs.isEmpty then i.items.filter (·.name.text == name) else []
    | _ => []) | throw "missing or ambiguous method"
  unless f.typeParams.isEmpty && f.params.length == 1 && !f.isSpec do throw "method signature"
  return f

/-- The Rust lowering asks for `fn(self) -> Bool` on the state type, and for a step constraint for
`fn(self, State) -> Bool`. -/
def resolve (items : List Item) (owner : String) (kind : FilterKind) (position : Nat) (e : Expr) :
    Except String Filter := do
  let some (o, n) := pair e | throw "constraint path"
  unless o.text == owner do throw "constraint owner"
  let f ← match kind with
    | .state => methodAt items o.text n.text
    | .step => stepAt items o.text n.text
  unless f.kind == .fn && f.selfParam.any (·.mode == .move) &&
      typeName? f.ret == some "Bool" do throw "constraint signature"
  return ⟨kind, position, n.text⟩

/-- Read a single constraint as a list of one, as in Rust's `Lowerer::list`.
An empty list is refused, since a claim could not name it. -/
def listed (items : List Item) (owner : String) : ModelEntry × Nat → Except String (List Filter)
  | (.set k v _, i) => match listOf v with
    | x :: xs => (x :: xs).mapM (resolve items owner (if k.text == "step_constraints" then .step else .state) i)
    | [] => throw ("empty " ++ k.text)
  | _ => throw "constraints setting"

/-- Identify the owner before reading any filters. The pinned endpoint
check requires self on next. Also accept the same state named explicitly. -/
private def endpointOwner (items : List Item) (es : List ModelEntry) : Except String String := do
  match endpoints items es with
  | .ok owner => return owner
  | .error why =>
    let some (a, _) := setting es "init" | throw why
    let some (b, _) := setting es "next" | throw why
    let some (o, i) := pair a | throw why
    let some (p, n) := pair b | throw why
    let [_] := items.filter (fun
      | .struct st => st.name.text == o.text && st.typeParams.isEmpty
      | _ => false) | throw why
    let .ok start := methodAt items o.text i.text | throw why
    let .ok step := stepAt items p.text n.text | throw why
    let [.mk _ input _] := step.params | throw why
    let state := fun t => [some o.text, some "Self"].contains (typeName? t)
    unless o.text == p.text && start.kind == .action && start.selfParam.isNone &&
        step.kind == .action && step.selfParam.isNone && state input &&
        state start.ret && state step.ret do throw why
    return o.text

/-- `admit` for all models. A constrained model goes through the same linker, composition,
refinement requests and validator, with every entry at its canonical position. So unknown settings
are still refused. The constraints stay in source order, repeated ones too. -/
def prepare (g : Graph) (m : String) : Except String (Plan × List Filter) :=
  match admit g m with
  | .ok p => .ok (p, [])
  | .error e => do
    let (linked, flat, items, es) ← canonical g m
    match es.zipIdx.filter (isFilter ·.1) with
    | [] => throw e
    | s :: rest => do
      unless distinct ((s :: rest).map (F0.Modules.key ·.1)) do throw "constraints setting"
      let owner ← endpointOwner items es
      let first ← listed items owner s
      let more ← rest.mapM (listed items owner)
      let plan ← planOf g linked flat m items es (strip flat m) (es.filter (!isFilter ·))
      return (plan, first ++ more.flatten)

/-- A constraint in force: what the source says, and its place in the function table. -/
structure Constraint where
  source : Filter
  pred : Nat

structure Context where
  base : Program
  /-- Every constraint in source order. The two lists that are evaluated both come from it. -/
  constraints : List Constraint

def Context.filters (c : Context) : List Constraint :=
  c.constraints.filter (·.source.kind matches .state)

def Context.steps (c : Context) : List Constraint :=
  c.constraints.filter (·.source.kind matches .step)

/-- Each constraint with its function. Different lengths give nothing, so none can be lost. -/
def attach : List Filter → List Nat → Option (List Constraint)
  | [], [] => some []
  | f :: fs, i :: is => (attach fs is).map (⟨f, i⟩ :: ·)
  | _, _ => none

/-- The entry point for all models. -/
def readC (g : Graph) (m : String) : Except Refusal Context :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (p, fs) => match loadWith p m (fs.map fun f => (f.kind, f.name)) with
    | .ok (q, is) => match attach fs is with
      | some ks => .ok ⟨q, ks⟩
      | none => .error (.gap (.frame "constraint"))
    | .gap w => .error (.gap w)
    | .stop w => .error (.stop w)

/-! ## What constraints mean -/

/-- A predicate of one state, or of a source and its successor. -/
def Program.holds (p : Program) (f : Nat) (vs : List V) : Res Bool :=
  match eval p.prog budget [] (.call f (vs.map .lit)) with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "constraint value")
  | .fault => .fault
  | .gap g => .gap g

/-- Every constraint in list order. A fault or a gap neither admits nor excludes. -/
def Program.meets (p : Program) (vs : List V) : List Constraint → Res Bool
  | [] => .ok true
  | k :: ks => match p.holds k.pred vs with
    | .ok true => p.meets vs ks
    | r => r

/-- The state constraints `ks` on one state. -/
def Program.admits (p : Program) (ks : List Constraint) (v : V) : Res Bool := p.meets [v] ks

/-- The range check and every invariant hold. The step is not looked at. -/
def Program.sound (p : Program) (v : V) : Bool := (p.slots v).all (· == .verdict .holds)

/-! State constraints alone. `Context.stepless` shows that this is what `Context.Filtered` means for
a model without step constraints. -/

/-- States the constraints admit, reached through states they admit. -/
inductive Within (p : Program) (ks : List Constraint) : V → Prop where
  | start : v ∈ p.starts → p.admits ks v = .ok true → Within p ks v
  | step : Within p ks v → w ∈ p.edges v → p.admits ks w = .ok true → Within p ks w

/-- A constraint admits a state, or excludes one on which every invariant holds. -/
def Boundary (p : Program) (ks : List Constraint) (v : V) : Prop :=
  p.admits ks v = .ok true ∨ (p.admits ks v = .ok false ∧ p.sound v = true)

/-- `diagnostic` and `edges` read the raw step. A state whose successors are all excluded is no
deadlock, and a state without successors still is one. -/
def Filtered (p : Program) (ks : List Constraint) : Prop :=
  (∃ v ∈ p.starts, p.admits ks v = .ok true) ∧
  (∀ v ∈ p.starts, Boundary p ks v) ∧
  ∀ v, Within p ks v → p.diagnostic v = .ok none ∧ ∀ w ∈ p.edges v, Boundary p ks w

/-! Both kinds of constraint. -/

/-- May the search go to `w`? `none` is a start, and `some v` is a step from `v`. The state
constraints come first. If they exclude `w`, no step constraint is evaluated. -/
def Context.lets (c : Context) (from_ : Option V) (w : V) : Res Bool :=
  match c.base.admits c.filters w with
  | .ok true => match from_ with
    | none => .ok true
    | some v => c.base.meets [v, w] c.steps
  | r => r

/-- The constraints let the search go to `w`, or stop it before a state on which every invariant
holds. A fault or a gap does neither. -/
def Context.Boundary (c : Context) (from_ : Option V) (w : V) : Prop :=
  c.lets from_ w = .ok true ∨ (c.lets from_ w = .ok false ∧ c.base.sound w = true)

/-- States reached from an admitted start by steps that the constraints let through. -/
inductive Context.Within (c : Context) : V → Prop where
  | start : v ∈ c.base.starts → c.lets none v = .ok true → c.Within v
  | step : c.Within v → w ∈ c.base.edges v → c.lets (some v) w = .ok true → c.Within w

/-- As in `Filtered`, deadlock is judged on the raw step. Every raw step from a state within the
constraints is judged, even one to a state that another step reaches. -/
def Context.Filtered (c : Context) : Prop :=
  (∃ v ∈ c.base.starts, c.lets none v = .ok true) ∧
  (∀ v ∈ c.base.starts, c.Boundary none v) ∧
  ∀ v, c.Within v → c.base.diagnostic v = .ok none ∧
    ∀ w ∈ c.base.edges v, c.Boundary (some v) w

/-- Is every state of a trace, last state first, one that the constraints let the search go to?
So `w :: v :: rest` needs `lets (some v) w`. -/
def Context.passes (c : Context) : List V → Bool
  | [] => false
  | [v] => c.lets none v == .ok true
  | w :: v :: rest => c.lets (some v) w == .ok true && c.passes (v :: rest)

def Context.Safe (c : Context) : Prop :=
  match c.constraints with
  | [] => c.base.Safe
  | _ :: _ => c.Filtered

/-- A trace of the raw step, last state first. Only one that the constraints let through whole is a
counterexample. -/
def Context.Violation (c : Context) (tr : List V) (f : Failure) : Prop :=
  c.base.Violation tr f ∧ c.passes tr = true

def BoundC (g : Graph) (m : String) (scope : Coverage) (c : Context) : Prop :=
  readC g m = .ok c ∧ c.base.scope = scope

/-- The model is safe within its constraints and the stated scope. -/
def SafeC (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ c, BoundC g m scope c ∧ c.Safe

def ViolationC (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : Failure) : Prop :=
  ∃ c, BoundC g m scope c ∧ c.Violation tr f

/-! ## What the constraints let through -/

theorem Context.lets_some {c : Context} {v w} :
    c.lets (some v) w = .ok true ↔ c.lets none w = .ok true ∧ c.base.meets [v, w] c.steps = .ok true := by
  unfold Context.lets
  split
  · simp
  · rename_i no
    constructor
    · exact fun h => absurd h (no ·)
    · exact fun h => absurd h.1 (no ·)

theorem Context.lets_none {c : Context} {w} : c.lets none w = c.base.admits c.filters w := by
  unfold Context.lets
  split
  · rename_i e; exact e.symm
  · rfl

/-- Whatever the source, the state constraints admit the target. -/
theorem Context.lets_admits {c : Context} {from_ w} (h : c.lets from_ w = .ok true) :
    c.base.admits c.filters w = .ok true := by
  rw [← Context.lets_none]
  cases from_ with
  | none => exact h
  | some v => exact (Context.lets_some.mp h).1

/-- Without step constraints the source makes no difference. -/
theorem Context.lets_stepless {c : Context} (h : c.steps = []) (from_ w) :
    c.lets from_ w = c.base.admits c.filters w := by
  unfold Context.lets
  split
  · rename_i e
    rw [e, h]
    cases from_ <;> rfl
  · rfl

/-- Every admitted state satisfies the state constraints. The symbolic engine uses this. -/
theorem Context.Within.admits {c : Context} {v} (h : c.Within v) :
    c.base.admits c.filters v = .ok true := by
  cases h with
  | start _ ok => exact Context.lets_admits ok
  | step _ _ ok => exact Context.lets_admits ok

theorem Context.passes_admits {c : Context} : ∀ {tr}, c.passes tr = true →
    ∀ v ∈ tr, c.base.admits c.filters v = .ok true
  | [_], h, _, m => by
    cases List.mem_singleton.mp m
    exact Context.lets_admits (eq_of_beq h)
  | _ :: _ :: _, h, x, m => by
    simp only [Context.passes, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact Context.lets_admits (eq_of_beq h.1)
    · exact Context.passes_admits h.2 x m

/-- Without step constraints, `Filtered` has its meaning for state constraints alone. -/
theorem Context.stepless {c : Context} (h : c.steps = []) :
    c.Filtered ↔ F0.V11.Filtered c.base c.filters := by
  have within : ∀ v, c.Within v ↔ F0.V11.Within c.base c.filters v := fun v =>
    ⟨fun k => by induction k with
      | start m ok => exact .start m (Context.lets_stepless h _ _ ▸ ok)
      | step _ e ok ih => exact .step ih e (Context.lets_stepless h _ _ ▸ ok),
     fun k => by induction k with
      | start m ok => exact .start m (Context.lets_stepless h _ _ ▸ ok)
      | step _ e ok ih => exact .step ih e (Context.lets_stepless h _ _ ▸ ok)⟩
  simp only [Context.Filtered, F0.V11.Filtered, Context.Boundary, F0.V11.Boundary,
    Context.lets_stepless h, within]

/-! ## Without constraints -/

/-- Asked for no extra predicates, the loader returns none. -/
theorem loadWith_nil {plan m p is} (h : loadWith plan m [] = .ok (p, is)) : is = [] := by
  unfold loadWith at h
  simp only [Bind.bind, Pure.pure, List.mapM_nil, Except.pure, Load.of] at h
  repeat' first | contradiction | (cases h; rfl) | split at h

theorem attach_nil {fs is} : attach fs is = some [] → fs = [] ∧ is = [] := by
  cases fs <;> cases is <;> simp [attach]

/-- What `admit` accepts, `prepare` accepts with the same plan and no constraints. -/
theorem prepare_plain {g m p} (h : admit g m = .ok p) : prepare g m = .ok (p, []) := by
  simp only [prepare, h]

theorem mapM_cons {α β} {f : α → Except String β} {x xs ys} (h : (x :: xs).mapM f = .ok ys) :
    ys ≠ [] := by
  simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first | contradiction | (cases h; simp) | split at h

/-- A setting that is accepted gives a constraint. -/
theorem listed_some {items owner s fs} (h : listed items owner s = .ok fs) : fs ≠ [] := by
  unfold listed at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact mapM_cons h

/-- A plan is that of `admit`, or it has constraints and the loader reads the rest. -/
theorem prepare_cases {g m p fs} (h : prepare g m = .ok (p, fs)) :
    admit g m = .ok p ∧ fs = [] ∨ fs ≠ [] ∧ p.source = g ∧
      ∃ es, p.view = ⟨viewOf (strip p.canonical m) m (es.filter (!isFilter ·)), parts es⟩ := by
  unfold prepare at h
  split at h
  · rename_i e
    cases h
    exact .inl ⟨e, rfl⟩
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i e
    have limited := listed_some e
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i k
    cases h
    obtain ⟨source, flat, view⟩ := planOf_shape k
    exact .inr ⟨by simp [limited], source, _, flat ▸ view⟩

theorem prepare_source {g m p fs} (h : prepare g m = .ok (p, fs)) : p.source = g := by
  rcases prepare_cases h with ⟨h, _⟩ | ⟨_, h, _⟩
  · exact admit_source h
  · exact h

theorem prepare_nil {g m p} (h : prepare g m = .ok (p, [])) : admit g m = .ok p := by
  rcases prepare_cases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact absurd rfl h

/-- `readC` finds no constraints exactly on what `read` accepts, and gives the same program. -/
theorem read_plain {g m p} : readC g m = .ok ⟨p, []⟩ ↔ read g m = .ok p := by
  constructor
  · intro h
    unfold readC at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i identity
    split at h <;> try contradiction
    rename_i plan fs hp
    split at h <;> try contradiction
    rename_i q is hl
    split at h <;> try contradiction
    rename_i ks ha
    cases h
    obtain ⟨rfl, rfl⟩ := attach_nil ha
    unfold read
    dsimp only
    rw [ite_eq_right identity, prepare_nil hp]
    simp only [load, Bind.bind, Pure.pure]
    simp only [List.map_nil] at hl
    rw [hl]
  · intro h
    unfold read at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i identity
    split at h <;> try contradiction
    rename_i plan hp
    split at h <;> try contradiction
    rename_i q hl
    cases h
    simp only [load, Bind.bind, Pure.pure] at hl
    split at hl <;> try contradiction
    rename_i pair e
    obtain ⟨q', is⟩ := pair
    cases hl
    unfold readC
    dsimp only
    rw [ite_eq_right identity, prepare_plain hp]
    simp only [List.map_nil, e]
    have : is = [] := loadWith_nil e
    subst this
    rfl

/-- Without constraints, `SafeC` is `Safe`. -/
theorem safe_plain {g m scope} :
    (∃ c, BoundC g m scope c ∧ c.constraints = [] ∧ c.Safe) ↔ Safe g m scope := by
  constructor
  · rintro ⟨⟨p, ks⟩, ⟨r, s⟩, rfl, safe⟩
    exact ⟨p, ⟨read_plain.mp r, s⟩, safe⟩
  · rintro ⟨p, ⟨r, s⟩, safe⟩
    exact ⟨⟨p, []⟩, ⟨read_plain.mpr r, s⟩, rfl, safe⟩

theorem safeC_of_safe {g m scope} (h : Safe g m scope) : SafeC g m scope := by
  obtain ⟨c, b, _, safe⟩ := safe_plain.mpr h
  exact ⟨c, b, safe⟩

theorem Context.passes_nil {p : Program} : ∀ {tr f}, p.Violation tr f → Context.passes ⟨p, []⟩ tr = true
  | [], _, h => h.elim
  | w :: rest, _, _ => all w rest
where
  all : ∀ w rest, Context.passes ⟨p, []⟩ (w :: rest) = true
    | _, [] => rfl
    | _, v :: rest => by
      simp only [Context.passes, all v rest, Bool.and_true]
      rfl

theorem Context.violation_nil {p : Program} {tr f} :
    Context.Violation ⟨p, []⟩ tr f ↔ p.Violation tr f :=
  ⟨(·.1), fun h => ⟨h, Context.passes_nil h⟩⟩

theorem violation_plain {g m scope tr f} :
    (∃ c, BoundC g m scope c ∧ c.constraints = [] ∧ c.Violation tr f) ↔ Violation g m scope tr f := by
  constructor
  · rintro ⟨⟨p, ks⟩, ⟨r, s⟩, rfl, bad⟩
    exact ⟨p, ⟨read_plain.mp r, s⟩, bad.1⟩
  · rintro ⟨p, ⟨r, s⟩, bad⟩
    exact ⟨⟨p, []⟩, ⟨read_plain.mpr r, s⟩, rfl, Context.violation_nil.mpr bad⟩

theorem violationC_of_violation {g m scope tr f} (h : Violation g m scope tr f) :
    ViolationC g m scope tr f := by
  obtain ⟨c, b, _, bad⟩ := violation_plain.mpr h
  exact ⟨c, b, bad⟩

theorem safeC_iff {g m scope c} (h : BoundC g m scope c) : SafeC g m scope ↔ c.Safe := by
  constructor
  · rintro ⟨d, hd, s⟩
    cases Except.ok.inj (hd.1.symm.trans h.1)
    exact s
  · exact fun s => ⟨c, h, s⟩

/-- The rule for constraints is not a second meaning: with none to apply, it is plain safety
of a model that has a start. -/
theorem filtered_nil {p : Program} : Filtered p [] ↔ p.starts ≠ [] ∧ p.Safe := by
  have within : ∀ v, Within p [] v ↔ Reached p v := fun v =>
    ⟨fun h => by induction h with
      | start h => exact .start h
      | step _ e _ ih => exact .step ih e,
     fun h => by induction h with
      | start h => exact .start h rfl
      | step _ e ih => exact .step ih e rfl⟩
  constructor
  · rintro ⟨⟨v, hv, _⟩, _, h⟩
    exact ⟨List.ne_nil_of_mem hv, fun v r => (h v ((within v).mpr r)).1⟩
  · rintro ⟨some, h⟩
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ some
    exact ⟨⟨v, hv, rfl⟩, fun _ _ => .inl rfl,
      fun v r => ⟨h v ((within v).mp r), fun _ _ => .inl rfl⟩⟩

/-! ## Each constraint is the function that the source names -/

theorem Load.bind_ok {α β} {x : Load α} {f : α → Load β} {b} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | gap | stop => cases h

theorem Load.of_ok {α} {x : M α} {a} (h : Load.of x = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

theorem ofRes_ok {α} {x : Res α} {a} (h : Load.of (ofRes x) = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

/-- The environment and the state type in which the loader reads the predicates of model `m`. -/
def Reads (plan : Plan) (m : String) (env : Env) (owner : String) : Prop :=
  ∃ path all items model consts e s o n,
    entryItems plan.view.graph = .ok (path, all) ∧ all.filter (!isTest ·) = items ∧
    selectModel m items = .ok model ∧ environment items (entriesOf model) = .ok (consts, env) ∧
    setting (entriesOf model) "init" = some (e, s) ∧ pair e = some (o, n) ∧ o.text = owner

/-- The function `i` of the environment is compiled into the table that the program runs. -/
def Compiles (env : Env) (p : Program) (i : Nat) : Prop :=
  ∃ roots linked, link env roots = .ok linked ∧ (false, i) ∈ roots ∧ p.prog.funcs = linked.funcs

/-- `i` is the function of the state type that the source entry names, with the signature that its
kind asks for, and the program runs it. -/
def Names (plan : Plan) (m : String) (p : Program) (f : Filter) (i : Nat) : Prop :=
  ∃ env owner, Reads plan m env owner ∧ predicateNamed env owner f.name f.kind = .ok i ∧
    Compiles env p i

theorem loadWith_reads {plan m extra p is} (h : loadWith plan m extra = .ok (p, is)) :
    ∃ env owner, Reads plan m env owner ∧
      extra.mapM (fun (kind, name) => predicateNamed env owner name kind) = .ok is ∧
      ∀ i ∈ is, Compiles env p i := by
  unfold loadWith at h
  obtain ⟨⟨path, all⟩, unit, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨model, chosen, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨⟨consts, env⟩, scope, h⟩ := Load.bind_ok h
  obtain ⟨defs, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, first, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  rename_i owner init
  have owned : ∃ e s o n, setting (entriesOf model) "init" = some (e, s) ∧ pair e = some (o, n) ∧
      o.text = owner := by
    unfold stateAction at first
    have first := Load.of_ok first
    split at first <;> try contradiction
    rename_i e s set
    split at first <;> try contradiction
    rename_i o n path
    split at first <;> try contradiction
    refine ⟨e, s, o, n, set, path, ?_⟩
    dsimp only at first
    split at first
    · exact (Prod.mk.inj (Except.ok.inj first)).1
    · cases first
  obtain ⟨e, s, o, n, set, path', same⟩ := owned
  refine ⟨env, owner, ⟨path, all, _, model, consts, e, s, o, n, ofRes_ok unit, rfl, ofRes_ok chosen,
    scope, set, path', same⟩, ?_⟩
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨asms, _, h⟩ := Load.bind_ok h
  obtain ⟨invs, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨terminal, _, h⟩ := Load.bind_ok h
  obtain ⟨maps, _, h⟩ := Load.bind_ok h
  obtain ⟨more, named, h⟩ := Load.bind_ok h
  obtain ⟨linked, table, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  cases h
  exact ⟨Load.of_ok named, fun i hi => ⟨_, linked, linkModel_link (Load.of_ok table), by simp [hi], rfl⟩⟩

theorem attach_source : ∀ {fs is ks}, attach fs is = some ks → ks.map (·.source) = fs
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | f :: fs, i :: is, ks, h => by
    simp only [attach, Option.map_eq_some_iff] at h
    obtain ⟨rest, e, rfl⟩ := h
    simp only [List.map_cons, attach_source e]

/-- If the names read as the indices one by one, each constraint has the index of its own name. -/
theorem attach_named {env owner} : ∀ {fs is ks}, attach fs is = some ks →
    (fs.map fun f => (f.kind, f.name)).mapM (fun (kind, name) => predicateNamed env owner name kind) =
      .ok is →
    ∀ k ∈ ks, k.pred ∈ is ∧ predicateNamed env owner k.source.name k.source.kind = .ok k.pred
  | [], [], _, h, _ => by cases h; simp
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | f :: fs, i :: is, ks, h, e => by
    simp only [attach, Option.map_eq_some_iff] at h
    obtain ⟨rest, tail, rfl⟩ := h
    simp only [List.map_cons, List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at e
    split at e <;> try contradiction
    rename_i j one
    split at e <;> try contradiction
    rename_i js more
    cases e
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨List.mem_cons_self, one⟩
    · obtain ⟨mem, name⟩ := attach_named tail more k hk
      exact ⟨List.mem_cons_of_mem _ mem, name⟩

/-- The constraints in force are those of the source, in its order, and the predicate attached to
each is the function that its entry names. -/
theorem attached {g m plan fs c} (p : prepare g m = .ok (plan, fs)) (r : readC g m = .ok c) :
    c.constraints.map (·.source) = fs ∧
      ∀ k ∈ c.constraints, Names plan m c.base k.source k.pred := by
  unfold readC at r
  dsimp only at r
  split at r <;> try contradiction
  rw [p] at r
  dsimp only at r
  split at r <;> try contradiction
  rename_i q is loaded
  split at r <;> try contradiction
  rename_i ks e
  cases r
  obtain ⟨env, owner, reads, names, table⟩ := loadWith_reads loaded
  refine ⟨attach_source e, fun k hk => ?_⟩
  obtain ⟨mem, name⟩ := attach_named e names k hk
  exact ⟨env, owner, reads, name, table _ mem⟩

/-! ## What a constraint cannot do -/

theorem Context.filtered {c : Context} (some : c.constraints ≠ []) : c.Safe ↔ c.Filtered := by
  unfold Context.Safe
  split
  · contradiction
  · rfl

/-- An excluded start that breaks an invariant rules out safety. -/
theorem hidden_start {c : Context} {v} (some : c.constraints ≠ []) (start : v ∈ c.base.starts)
    (out : c.lets none v ≠ .ok true) (bad : c.base.sound v = false) : ¬ c.Safe := by
  intro h
  rcases ((Context.filtered some).mp h).2.1 v start with ok | ⟨_, ok⟩
  · exact out ok
  · rw [bad] at ok; cases ok

/-- So does a step that is not let through, whichever kind of constraint stops it. -/
theorem hidden_step {c : Context} {v w} (limited : c.constraints ≠ []) (inside : c.Within v)
    (next : w ∈ c.base.edges v) (out : c.lets (some v) w ≠ .ok true)
    (bad : c.base.sound w = false) : ¬ c.Safe := by
  intro h
  rcases (((Context.filtered limited).mp h).2.2 v inside).2 w next with ok | ⟨_, ok⟩
  · exact out ok
  · rw [bad] at ok; cases ok

/-- A step whose constraint faults or meets a gap rules it out too, wherever else the target is
reached from. -/
theorem unjudged_step {c : Context} {v w} (limited : c.constraints ≠ []) (inside : c.Within v)
    (next : w ∈ c.base.edges v) (out : ∀ b, c.lets (some v) w ≠ .ok b) : ¬ c.Safe := by
  intro h
  rcases (((Context.filtered limited).mp h).2.2 v inside).2 w next with ok | ⟨ok, _⟩
  · exact out _ ok
  · exact out _ ok

/-- Constraints that admit no start leave nothing to call safe. -/
theorem no_start {c : Context} (some : c.constraints ≠ [])
    (out : ∀ v ∈ c.base.starts, c.lets none v ≠ .ok true) : ¬ c.Safe := by
  intro h
  obtain ⟨v, hv, ok⟩ := ((Context.filtered some).mp h).1
  exact out v hv ok

/-- An admitted state that is not clean rules out safety: a failure, a raw deadlock or a gap. -/
theorem unclean {c : Context} {v} (some : c.constraints ≠ []) (inside : c.Within v)
    (bad : c.base.diagnostic v ≠ .ok none) : ¬ c.Safe :=
  fun h => bad (((Context.filtered some).mp h).2.2 v inside).1

theorem path_within {c : Context} : ∀ {tr v}, c.base.path (v :: tr) →
    c.passes (v :: tr) = true → c.Within v
  | [], _, h, a => .start h (eq_of_beq a)
  | _ :: _, _, h, a => by
    simp only [Context.passes, Bool.and_eq_true] at a
    exact .step (path_within h.1 a.2) h.2 (eq_of_beq a.1)

/-- No model has both verdicts, whatever its constraints. -/
theorem exclusiveC {g m scope scope' tr f} (s : SafeC g m scope) :
    ¬ ViolationC g m scope' tr f := by
  rintro ⟨d, hd, bad⟩
  obtain ⟨c, hc, safe⟩ := s
  have same := Except.ok.inj (hc.1.symm.trans hd.1)
  subst same
  cases tr with
  | nil => exact bad.1
  | cons w rest =>
    have last := bad.1.2.2
    by_cases k : c.constraints = []
    · obtain ⟨p, ks⟩ := c
      cases k
      have := safe w (path_reached bad.1.1)
      rw [last] at this
      cases this
    · exact unclean k (path_within bad.1.1 bad.2) (by rw [last]; nofun) safe

end F0.V11
