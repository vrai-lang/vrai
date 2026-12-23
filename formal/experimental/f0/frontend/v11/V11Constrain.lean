import V11Replay

/-!
# Models with state constraints

`readC` reads every model that `read` does, and those that set `constraints`. A constraint cuts
the search. It must not hide a failure, so `Filtered` asks for more than safety of the admitted
states: a state that a constraint excludes must still satisfy the invariants, and deadlock is
judged before constraints apply. Both kinds of model run on one `Program` and one evaluator.
Without constraints, `SafeC` is `Safe` and `ViolationC` is `Violation`.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Reading the setting -/

def isFilter : ModelEntry → Bool
  | .set k .. => k.text == "constraints"
  | _ => false

/-- The graph without the constraints of model `m`. Nothing else changes. -/
def strip (g : Graph) (m : String) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model x => .model (if x.name.text == m then
          { x with entries := x.entries.filter (!isFilter ·) } else x)
      | x => x } } }

/-- One listed constraint: the position of the setting, and the method it names. -/
structure Filter where
  position : Nat
  name : String

/-- The Rust lowering asks for `fn(self) -> Bool` on the state type. -/
def resolve (items : List Item) (owner : String) (position : Nat) (e : Expr) :
    Except String Filter := do
  let some (o, n) := pair e | throw "constraint path"
  unless o.text == owner do throw "constraint owner"
  let f ← methodAt items o.text n.text
  unless f.kind == .fn && f.selfParam.any (·.mode == .move) &&
      typeName? f.ret == some "Bool" do throw "constraint signature"
  return ⟨position, n.text⟩

/-- `Loading.prepare` for the entries other than `constraints`: the same linker, composition,
refinement requests and validator, with every entry at its canonical position. So `terminal`,
`step_constraints` and unknown settings are still refused. -/
def prepare (g : Graph) (m : String) : Except String (Plan × List Filter) := do
  let linked ← Integrated.modules g m
  let flat ← Integrated.models linked m
  let .ok (_, items) := entryItems flat | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  let es := model.entries
  match es.zipIdx.filter (isFilter ·.1) with
  | [] => return (← Loading.prepare g m, [])
  | [(.set _ (.mk (.seq xs) _) _, i)] =>
    if xs.isEmpty then throw "empty constraints"
    let owner ← endpoints items es
    let filters ← xs.mapM (resolve items owner i)
    let rest := es.filter (!isFilter ·)
    let refs := es.zipIdx.filterMap fun
      | (.refines rs _, i) => some (rs, i)
      | _ => none
    let pending ← match refs with
      | [] => pure []
      | [(rs, i)] => do
        if rs.isEmpty then throw "empty refinement"
        let .ok r := Modules.resolve g m | throw "refinement link"
        rs.mapM (obligation items r.specs owner i)
      | _ => throw "duplicate refinement setting"
    validate items (rest.filter fun | .refines .. => false | _ => true)
    return (⟨g, flat, ⟨(view (strip flat m) m rest).graph, partition es⟩, pending⟩, filters)
  | _ => throw "constraints setting"

/-- A constraint in force: where the source sets it, and its place in the function table. -/
structure Constraint where
  setting : String × Nat
  pred : Nat

structure Context where
  base : Program
  filters : List Constraint

/-- Each constraint with its function. Different lengths give nothing, so none can be lost. -/
def attach : List Filter → List Nat → Option (List Constraint)
  | [], [] => some []
  | f :: fs, i :: is => (attach fs is).map (⟨("constraints", f.position), i⟩ :: ·)
  | _, _ => none

/-- The entry point for all models. -/
def readC (g : Graph) (m : String) : Except Refusal Context :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (p, fs) => match loadWith p m (fs.map (·.name)) with
    | .ok (q, is) => match attach fs is with
      | some ks => .ok ⟨q, ks⟩
      | none => .error (.gap (.frame "constraint"))
    | .gap w => .error (.gap w)
    | .stop w => .error (.stop w)

/-! ## What constraints mean -/

def Program.holds (p : Program) (f : Nat) (v : V) : Res Bool :=
  match eval p.prog budget [] (.call f [.lit v]) with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "constraint value")
  | .fault => .fault
  | .gap g => .gap g

/-- Every constraint in list order. A fault or a gap neither admits nor excludes a state. -/
def Program.admits (p : Program) : List Constraint → V → Res Bool
  | [], _ => .ok true
  | k :: ks, v => match p.holds k.pred v with
    | .ok true => p.admits ks v
    | r => r

/-- The range check and every invariant hold. The step is not looked at. -/
def Program.sound (p : Program) (v : V) : Bool := (p.slots v).all (· == .verdict .holds)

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

def Context.Safe (c : Context) : Prop :=
  match c.filters with
  | [] => c.base.Safe
  | _ :: _ => Filtered c.base c.filters

/-- A trace of the raw step, last state first. Only one that the constraints admit whole is a
counterexample. -/
def Context.Violation (c : Context) (tr : List V) (f : Failure) : Prop :=
  c.base.Violation tr f ∧ ∀ v ∈ tr, c.base.admits c.filters v = .ok true

def BoundC (g : Graph) (m : String) (scope : Coverage) (c : Context) : Prop :=
  readC g m = .ok c ∧ c.base.scope = scope

/-- The model is safe within its constraints and the stated scope. -/
def SafeC (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ c, BoundC g m scope c ∧ c.Safe

def ViolationC (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : Failure) : Prop :=
  ∃ c, BoundC g m scope c ∧ c.Violation tr f

/-! ## Without constraints -/

/-- Asked for no extra predicates, the loader returns none. -/
theorem loadWith_nil {plan m p is} (h : loadWith plan m [] = .ok (p, is)) : is = [] := by
  unfold loadWith at h
  simp only [Bind.bind, Pure.pure, List.mapM_nil, Except.pure, Load.of] at h
  repeat' first | contradiction | (cases h; rfl) | split at h

theorem attach_nil {fs is} : attach fs is = some [] → fs = [] ∧ is = [] := by
  cases fs <;> cases is <;> simp [attach]

/-- What v1.0 admission accepts, `prepare` accepts with the same plan and no constraints. -/
theorem prepare_plain {g m p} (h : Loading.prepare g m = .ok p) : prepare g m = .ok (p, []) := by
  have whole := h
  unfold Loading.prepare at h
  unfold prepare
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  split at h <;> try contradiction
  rename_i linked hl
  split at h <;> try contradiction
  rename_i flat hf
  split at h <;> try contradiction
  rename_i u items hi
  split at h <;> try contradiction
  rename_i model hm
  have none : ∀ e ∈ model.entries, isFilter e = false := by
    intro e he
    have checked : ∀ xs, Frontend.validate items xs = .ok () → e ∈ xs → isFilter e = false := by
      intro xs ok mem
      have := Frontend.no_restrictions ok e mem
      cases e <;> simp_all [Frontend.restricted, isFilter]
    cases kind : isFilter e with
    | false => rfl
    | true =>
      exfalso
      have keep : e ∈ model.entries.filter fun | .refines .. => false | _ => true := by
        rw [List.mem_filter]
        exact ⟨he, by cases e <;> simp_all [isFilter]⟩
      split at h
      · split at h <;> try contradiction
        rename_i q hq
        obtain ⟨_, items', x, hi', hx, ok, _⟩ := Frontend.exact_view hq
        rw [hi] at hi'
        cases hi'
        rw [hm] at hx
        cases hx
        exact absurd (checked _ ok he) (by simp [kind])
      · repeat' first | contradiction | split at h
        all_goals exact absurd (checked _ (by assumption) keep) (by simp [kind])
  have empty : model.entries.zipIdx.filter (isFilter ·.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [none x.1 (List.fst_mem_of_mem_zipIdx hx)]
  simp only [hi, hm, empty, whole]

/-- Every plan keeps the source it was made from. -/
theorem plan_source {g m p} (h : Loading.prepare g m = .ok p) : p.source = g := by
  unfold Loading.prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first | contradiction | (cases h; rfl) | split at h

theorem prepare_source {g m p fs} (h : prepare g m = .ok (p, fs)) : p.source = g := by
  unfold prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; rfl)
    | (cases h; exact plan_source (by assumption))
    | split at h

theorem mapM_cons {α β} {f : α → Except String β} {x xs ys} (h : (x :: xs).mapM f = .ok ys) :
    ys ≠ [] := by
  simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first | contradiction | (cases h; simp) | split at h

theorem prepare_nil {g m p} (h : prepare g m = .ok (p, [])) : Loading.prepare g m = .ok p := by
  unfold prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  · split at h <;> try contradiction
    cases h
    assumption
  · rename_i xs _ _ _ _
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i ks e
      have := mapM_cons e
      repeat' first
        | contradiction
        | (cases h; exact absurd rfl this)
        | split at h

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
    (∃ c, BoundC g m scope c ∧ c.filters = [] ∧ c.Safe) ↔ Safe g m scope := by
  constructor
  · rintro ⟨⟨p, ks⟩, ⟨r, s⟩, rfl, safe⟩
    exact ⟨p, ⟨read_plain.mp r, s⟩, safe⟩
  · rintro ⟨p, ⟨r, s⟩, safe⟩
    exact ⟨⟨p, []⟩, ⟨read_plain.mpr r, s⟩, rfl, safe⟩

theorem safeC_of_safe {g m scope} (h : Safe g m scope) : SafeC g m scope := by
  obtain ⟨c, b, _, safe⟩ := safe_plain.mpr h
  exact ⟨c, b, safe⟩

theorem Context.violation_nil {p : Program} {tr f} :
    Context.Violation ⟨p, []⟩ tr f ↔ p.Violation tr f :=
  ⟨(·.1), fun h => ⟨h, fun _ _ => rfl⟩⟩

theorem violation_plain {g m scope tr f} :
    (∃ c, BoundC g m scope c ∧ c.filters = [] ∧ c.Violation tr f) ↔ Violation g m scope tr f := by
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

/-! ## What a constraint cannot do -/

theorem Context.filtered {c : Context} (some : c.filters ≠ []) :
    c.Safe ↔ Filtered c.base c.filters := by
  unfold Context.Safe
  split
  · contradiction
  · rfl

/-- An excluded start that breaks an invariant rules out safety. -/
theorem hidden_start {c : Context} {v} (some : c.filters ≠ []) (start : v ∈ c.base.starts)
    (out : c.base.admits c.filters v ≠ .ok true) (bad : c.base.sound v = false) : ¬ c.Safe := by
  intro h
  rcases ((Context.filtered some).mp h).2.1 v start with ok | ⟨_, ok⟩
  · exact out ok
  · rw [bad] at ok; cases ok

/-- So does an excluded successor. -/
theorem hidden_successor {c : Context} {v w} (some : c.filters ≠ [])
    (inside : Within c.base c.filters v) (next : w ∈ c.base.edges v)
    (out : c.base.admits c.filters w ≠ .ok true) (bad : c.base.sound w = false) : ¬ c.Safe := by
  intro h
  rcases (((Context.filtered some).mp h).2.2 v inside).2 w next with ok | ⟨_, ok⟩
  · exact out ok
  · rw [bad] at ok; cases ok

/-- Constraints that admit no start leave nothing to call safe. -/
theorem no_start {c : Context} (some : c.filters ≠ [])
    (out : ∀ v ∈ c.base.starts, c.base.admits c.filters v ≠ .ok true) : ¬ c.Safe := by
  intro h
  obtain ⟨v, hv, ok⟩ := ((Context.filtered some).mp h).1
  exact out v hv ok

/-- An admitted state that is not clean rules out safety: a failure, a raw deadlock or a gap. -/
theorem unclean {c : Context} {v} (some : c.filters ≠ []) (inside : Within c.base c.filters v)
    (bad : c.base.diagnostic v ≠ .ok none) : ¬ c.Safe :=
  fun h => bad (((Context.filtered some).mp h).2.2 v inside).1

theorem path_within {p : Program} {ks} : ∀ {tr v}, p.path (v :: tr) →
    (∀ w ∈ v :: tr, p.admits ks w = .ok true) → Within p ks v
  | [], _, h, a => .start h (a _ (by simp))
  | _ :: _, _, h, a =>
    .step (path_within h.1 fun w m => a w (List.mem_cons_of_mem _ m)) h.2 (a _ (by simp))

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
    by_cases k : c.filters = []
    · obtain ⟨p, ks⟩ := c
      cases k
      have := safe w (path_reached bad.1.1)
      rw [last] at this
      cases this
    · exact unclean k (path_within bad.1.1 bad.2) (by rw [last]; nofun) safe

/-! ## Certificates -/

def admitted (c : Context) (v : V) : Bool :=
  match c.base.admits c.filters v with | .ok true => true | _ => false

/-- The constraints exclude this state, and it breaks no invariant. -/
def outside (c : Context) (v : V) : Bool :=
  match c.base.admits c.filters v with | .ok false => c.base.sound v | _ => false

/-- An admitted state without a failure, whose successors are in the set or rightly excluded. -/
def goodC (c : Context) (all : Tree) (v : V) : Bool :=
  admitted c v && match c.base.look v with
    | .ok (ws, none) => ws.all fun w => all.has w || outside c w
    | _ => false

def startsC (c : Context) (all : Tree) : Bool :=
  !c.filters.isEmpty && c.base.starts.any all.has &&
    c.base.starts.all fun v => all.has v || outside c v

def CleanC (c : Context) (all t : Tree) : Prop := t.every (goodC c all) = true

theorem CleanC.node {c all l v r} (a : CleanC c all l) (b : goodC c all v = true)
    (d : CleanC c all r) : CleanC c all (.node l v r) := by
  simp only [CleanC, Tree.every] at *
  simp only [a, b, d, Bool.and_self]

theorem admitted_iff {c : Context} {v} :
    admitted c v = true ↔ c.base.admits c.filters v = .ok true := by
  unfold admitted
  split <;> simp_all

theorem outside_sound {c : Context} {v} (h : outside c v = true) :
    c.base.admits c.filters v = .ok false ∧ c.base.sound v = true := by
  unfold outside at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem closedC {c : Context} {all} (first : startsC c all = true) (body : CleanC c all all) :
    c.Safe := by
  simp only [startsC, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at first
  obtain ⟨⟨some, v, hv, h⟩, starts⟩ := first
  have at_ : ∀ v, all.has v = true → goodC c all v = true := fun v h =>
    Tree.every_mem body (Tree.mem_of_has h)
  have yes : ∀ v, all.has v = true → c.base.admits c.filters v = .ok true := fun v h => by
    have := at_ v h
    simp only [goodC, Bool.and_eq_true] at this
    exact admitted_iff.mp this.1
  have edge : ∀ v, all.has v = true ∨ outside c v = true → Boundary c.base c.filters v :=
    fun v h => h.elim (.inl <| yes v ·) (.inr <| outside_sound ·)
  have step : ∀ v, all.has v = true → c.base.diagnostic v = .ok none ∧
      ∀ w ∈ c.base.edges v, all.has w = true ∨ outside c w = true := by
    intro v h
    have := at_ v h
    simp only [goodC, Bool.and_eq_true] at this
    obtain ⟨_, k⟩ := this
    split at k
    · rename_i ws e
      simp only [List.all_eq_true, Bool.or_eq_true] at k
      refine ⟨by simp only [Program.diagnostic, e], fun w hw => ?_⟩
      simp only [Program.edges, e, mem_dedup] at hw
      exact k w hw
    · cases k
  have only : ∀ w, all.has w = true ∨ outside c w = true →
      c.base.admits c.filters w = .ok true → all.has w = true := by
    intro w h ok
    rcases h with h | h
    · exact h
    · rw [(outside_sound h).1] at ok; cases ok
  have inside : ∀ v, Within c.base c.filters v → all.has v = true := by
    intro v h
    induction h with
    | start h ok => exact only _ (starts _ h) ok
    | step _ e ok ih => exact only _ ((step _ ih).2 _ e) ok
  rw [Context.filtered (by intro e; simp [e] at some)]
  exact ⟨⟨v, hv, yes v h⟩, fun v h => edge v (starts v h),
    fun v h => ⟨(step v (inside v h)).1, fun w hw => edge w ((step v (inside v h)).2 w hw)⟩⟩

theorem safeC {g m scope c all} (bound : BoundC g m scope c) (first : startsC c all = true)
    (body : CleanC c all all) : SafeC g m scope := ⟨c, bound, closedC first body⟩

def brokenC (c : Context) (tr : List V) (f : Failure) : Bool :=
  tr.all (admitted c) && broken c.base tr f

theorem violationC {g m scope c tr f} (bound : BoundC g m scope c)
    (h : brokenC c tr f = true) : ViolationC g m scope tr f := by
  simp only [brokenC, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨c, bound, broken_sound h.2, fun v hv => admitted_iff.mp (h.1 v hv)⟩

end F0.V11
