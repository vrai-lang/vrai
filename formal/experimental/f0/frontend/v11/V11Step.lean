import V11Constrain

/-!
# Step properties

A step property is `fn(self, State) -> Bool`, and every step that changes the state must satisfy it.
It is an obligation and never a filter: no property decides where the search goes. So the state
semantics here is the one of `readC`, unchanged, and a safe model with properties is a safe model
of `V11Constrain` whose steps satisfy them.

As in the Rust engine (`search.rs`, `Look::look`):

- every raw step from a state within the constraints is judged, also one to a state that a constraint
  excludes, and one to a state that another step reaches;
- a step from a state to itself satisfies every property, and none is evaluated on it;
- the properties are asked in list order, and the first that does not hold is reported. False and a
  fault are two different failures;
- the constraints and the invariants of the target come first. If a constraint faults, or the target
  breaks an invariant, the step is no counterexample to a property.

A gap in any property of the list is no verdict, even after one that is false.

This file is a part of the statement. What checks a certificate is in `V11StepCert`, and nothing
here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-- A step, by its two states. A property is asked about `source` as `self`, and `target` second. -/
structure Edge where
  source : V
  target : V
  deriving DecidableEq

/-- Why a step fails, by the place of the property in its list, from 0. These places are not the slots
of `SourceSem.Failure`, which number the predicates of one state. -/
inductive StepFailure where
  | stepPropertyFalse (slot : Nat)
  | stepPropertyFault (slot : Nat)
  deriving DecidableEq

/-! ## Reading the setting -/

/-- The setting as the source has it: its position in the model, and the methods it lists. -/
structure Listing where
  position : Nat
  names : List String
  deriving DecidableEq

def isStepSetting : ModelEntry → Bool := sets ["step_properties"]

/-- The step properties of model `m`. The plan lists the setting among the omissions of the state
semantics, an empty one too, and that is where this reads it. `none` is a model without the setting. -/
def listing (p : Plan) (m : String) : Except String (Option Listing) :=
  match p.view.metadata.excluded.filter (isStepSetting ·.1) with
  | [] => .ok none
  | [(.set _ (.mk (.seq xs) _) _, i)] => do
    let .ok (_, items) := entryItems p.canonical | throw "unit"
    let .ok model := selectModel m items | throw "selection"
    let owner ← endpoints items model.entries
    let fs ← xs.mapM (resolve items owner .step i)
    return some ⟨i, fs.map (·.name)⟩
  | _ => throw "step_properties setting"

/-- A property in force: its place in the list, its method, and its place in the function table. -/
structure StepProperty where
  slot : Nat
  name : String
  pred : Nat

/-- Each name with its function, numbered from `n`. Different lengths give nothing. -/
def numbered : Nat → List String → List Nat → Option (List StepProperty)
  | _, [], [] => some []
  | n, x :: xs, i :: is => (numbered (n + 1) xs is).map (⟨n, x, i⟩ :: ·)
  | _, _, _ => none

structure StepContext where
  /-- What `readC` gives. It alone decides the states, the steps and every failure of a state. -/
  context : Context
  /-- The same model, loaded with the properties in its function table. Only they are run on it. -/
  table : Program
  setting : Option Listing
  properties : List StepProperty

/-- The entry point for a model whose steps are judged. -/
def readS (g : Graph) (m : String) : Except Refusal StepContext :=
  match readC g m with
  | .error e => .error e
  | .ok c => match prepare g m with
    | .error e => .error (.admission e)
    | .ok (p, _) => match listing p m with
      | .error e => .error (.admission e)
      | .ok none => .ok ⟨c, c.base, none, []⟩
      | .ok (some l) => match loadWith p m (l.names.map (FilterKind.step, ·)) with
        | .ok (q, is) => match numbered 0 l.names is with
          | some ks => .ok ⟨c, q, some l, ks⟩
          | none => .error (.gap (.frame "step property"))
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)

/-! ## What a step owes -/

/-- The first property that does not hold of the step. A gap anywhere in the list is no verdict. -/
def Program.scan (p : Program) (e : Edge) : List StepProperty → Res (Option StepFailure)
  | [] => .ok none
  | k :: ks => match p.scan e ks with
    | .gap g => .gap g
    | rest => match p.holds k.pred [e.source, e.target] with
      | .gap g => .gap g
      | .ok true => rest
      | .ok false => .ok (some (.stepPropertyFalse k.slot))
      | .fault => .ok (some (.stepPropertyFault k.slot))

def StepContext.judge (s : StepContext) (e : Edge) : Res (Option StepFailure) :=
  if e.source.same e.target then .ok none else s.table.scan e s.properties

/-- A raw step from a state within the constraints. The target may be excluded, or known already. -/
structure StepContext.Takes (s : StepContext) (e : Edge) : Prop where
  inside : s.context.Within e.source
  raw : e.target ∈ s.context.base.edges e.source

/-- Every step that the search takes satisfies every property. -/
def StepContext.Holds (s : StepContext) : Prop := ∀ e, s.Takes e → s.judge e = .ok none

def StepContext.Safe (s : StepContext) : Prop := s.context.Safe ∧ s.Holds

/-- What comes before the properties of a step: the constraints admit or exclude the target, without a
fault or a gap, and no invariant fails there. Whether they admit it makes no difference. -/
structure Context.Settled (c : Context) (e : Edge) : Prop where
  answered : ∃ b, c.lets (some e.source) e.target = .ok b
  sound : c.base.sound e.target = true

/-- Does every step of a trace, last state first, satisfy the properties? -/
def StepContext.quiet (s : StepContext) : List V → Prop
  | w :: v :: rest => s.judge ⟨v, w⟩ = .ok none ∧ s.quiet (v :: rest)
  | _ => True

/-- The step `e` fails with `f`, after a trace that ends in its source. `before` has the earlier
states, last first. The constraints admit the whole trace, and nothing on it fails. They need not
admit the target, so `Context.passes` is asked about the trace and never about the last step. -/
structure StepContext.Witness (s : StepContext) (before : List V) (e : Edge) (f : StepFailure) :
    Prop where
  path : s.context.base.path (e.source :: before)
  admitted : s.context.passes (e.source :: before) = true
  clean : ∀ v ∈ e.source :: before, s.context.base.diagnostic v = .ok none
  quiet : s.quiet (e.source :: before)
  raw : e.target ∈ s.context.base.edges e.source
  settled : s.context.Settled e
  fails : s.judge e = .ok (some f)

/-- A trace, last state first, whose last step fails with `f`. It has at least one step. -/
def StepContext.Violation (s : StepContext) (tr : List V) (f : StepFailure) : Prop :=
  match tr with
  | w :: v :: before => s.Witness before ⟨v, w⟩ f
  | _ => False

def BoundS (g : Graph) (m : String) (scope : Coverage) (s : StepContext) : Prop :=
  readS g m = .ok s ∧ s.context.base.scope = scope

/-- `SafeC`, and every step satisfies the step properties. The scope is that of `SafeC`, so it still
lists the setting. `StepStatementV11` says what a claim covers. -/
def SafeS (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ s, BoundS g m scope s ∧ s.Safe

def ViolationS (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : StepFailure) : Prop :=
  ∃ s, BoundS g m scope s ∧ s.Violation tr f

/-! ## The state semantics is that of `readC` -/

theorem readS_context {g m s} (h : readS g m = .ok s) : readC g m = .ok s.context := by
  unfold readS at h
  repeat' first | contradiction | (cases h; assumption) | split at h

theorem boundC_of_boundS {g m scope s} (h : BoundS g m scope s) : BoundC g m scope s.context :=
  ⟨readS_context h.1, h.2⟩

/-- Judging the steps never makes a model safe that was not. -/
theorem safeC_of_safeS {g m scope} : SafeS g m scope → SafeC g m scope
  | ⟨s, b, safe⟩ => ⟨s.context, boundC_of_boundS b, safe.1⟩

/-- A proof of `SafeC` is the first half of `SafeS`, as it stands. -/
theorem safeS_of_safeC {g m scope s} (bound : BoundS g m scope s) (states : SafeC g m scope)
    (steps : s.Holds) : SafeS g m scope := by
  obtain ⟨c, b, safe⟩ := states
  cases Except.ok.inj (b.1.symm.trans (readS_context bound.1))
  exact ⟨s, bound, safe, steps⟩

/-! ## Without step properties -/

theorem StepContext.judge_nil {s : StepContext} (h : s.properties = []) (e : Edge) :
    s.judge e = .ok none := by
  unfold StepContext.judge
  rw [h]
  split <;> rfl

/-- With no property to judge, safety is what it was. -/
theorem StepContext.safe_nil {s : StepContext} (h : s.properties = []) :
    s.Safe ↔ s.context.Safe :=
  ⟨(·.1), fun k => ⟨k, fun e _ => StepContext.judge_nil h e⟩⟩

theorem StepContext.violation_nil {s : StepContext} (h : s.properties = []) {tr f} :
    ¬ s.Violation tr f := by
  unfold StepContext.Violation
  split
  · intro w
    have := w.fails
    rw [StepContext.judge_nil h] at this
    cases this
  · exact id

/-- The model does not set `step_properties`. -/
def StepFree (g : Graph) (m : String) : Prop :=
  ∃ plan fs, prepare g m = .ok (plan, fs) ∧ listing plan m = .ok none

/-- Such a model is read as before. -/
theorem readS_free {g m c} (free : StepFree g m) (h : readC g m = .ok c) :
    readS g m = .ok ⟨c, c.base, none, []⟩ := by
  obtain ⟨plan, fs, p, l⟩ := free
  simp only [readS, h, p, l]

/-- **Preservation.** Without the setting, `SafeS` is `SafeC` and no step fails. -/
theorem safeS_free {g m scope} (free : StepFree g m) : SafeS g m scope ↔ SafeC g m scope := by
  refine ⟨safeC_of_safeS, ?_⟩
  rintro ⟨c, b, safe⟩
  exact ⟨_, ⟨readS_free free b.1, b.2⟩, (StepContext.safe_nil rfl).mpr safe⟩

theorem violationS_free {g m scope tr f} (free : StepFree g m) : ¬ ViolationS g m scope tr f := by
  rintro ⟨s, b, bad⟩
  have same := Except.ok.inj (b.1.symm.trans (readS_free free (readS_context b.1)))
  exact StepContext.violation_nil (congrArg StepContext.properties same) bad

/-! ## Each property is the function that the source names -/

theorem numbered_names : ∀ {xs is n ks}, numbered n xs is = some ks →
    ks.map (·.name) = xs ∧ ks.map (·.slot) = List.range' n xs.length
  | [], [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | x :: xs, i :: is, n, ks, h => by
    simp only [numbered, Option.map_eq_some_iff] at h
    obtain ⟨rest, e, rfl⟩ := h
    obtain ⟨names, slots⟩ := numbered_names e
    simp [names, slots, List.range'_succ]

/-- If the names read as the indices one by one, each property has the index of its own name. -/
theorem numbered_preds {env owner} : ∀ {xs is n ks}, numbered n xs is = some ks →
    (xs.map (FilterKind.step, ·)).mapM (fun (kind, name) => predicateNamed env owner name kind) =
      .ok is →
    ∀ k ∈ ks, k.pred ∈ is ∧ predicateNamed env owner k.name .step = .ok k.pred
  | [], [], _, _, h, _ => by cases h; simp
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | x :: xs, i :: is, n, ks, h, e => by
    simp only [numbered, Option.map_eq_some_iff] at h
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
    · obtain ⟨mem, name⟩ := numbered_preds tail more k hk
      exact ⟨List.mem_cons_of_mem _ mem, name⟩

/-- The names that the source lists, none without the setting. -/
def StepContext.names (s : StepContext) : List String := (s.setting.map (·.names)).getD []

/-- The properties in force are those of the source, all of them and in its order, and each is the
function that its entry names, compiled into the table that it runs on. -/
theorem attachedS {g m plan fs s} (p : prepare g m = .ok (plan, fs)) (r : readS g m = .ok s) :
    listing plan m = .ok s.setting ∧ s.properties.map (·.name) = s.names ∧
      s.properties.map (·.slot) = List.range s.names.length ∧
      ∀ k ∈ s.properties, ∃ env owner, Reads plan m env owner ∧
        predicateNamed env owner k.name .step = .ok k.pred ∧ Compiles env s.table k.pred := by
  unfold readS at r
  split at r <;> try contradiction
  rw [p] at r
  dsimp only at r
  split at r <;> try contradiction
  · rename_i l
    cases r
    exact ⟨l, rfl, rfl, by simp⟩
  · rename_i l e
    split at r <;> try contradiction
    rename_i q is loaded
    split at r <;> try contradiction
    rename_i ks n
    cases r
    obtain ⟨names, slots⟩ := numbered_names n
    obtain ⟨env, owner, reads, read, table⟩ := loadWith_reads loaded
    refine ⟨e, names, by rw [slots, List.range_eq_range']; rfl, fun k hk => ?_⟩
    obtain ⟨mem, name⟩ := numbered_preds n read k hk
    exact ⟨env, owner, reads, name, table _ mem⟩

/-! ## What a failure says -/

/-- The property that a failure names, and what it gave. -/
def Program.breaks (p : Program) (e : Edge) (k : StepProperty) (f : StepFailure) : Prop :=
  f = .stepPropertyFalse k.slot ∧ p.holds k.pred [e.source, e.target] = .ok false ∨
    f = .stepPropertyFault k.slot ∧ p.holds k.pred [e.source, e.target] = .fault

theorem Program.scan_first {p : Program} {e f} : ∀ {ks}, p.scan e ks = .ok (some f) →
    ∃ before k after, ks = before ++ k :: after ∧ p.breaks e k f ∧
      ∀ j ∈ before, p.holds j.pred [e.source, e.target] = .ok true
  | [], h => by cases h
  | k :: ks, h => by
    unfold Program.scan at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i yes
        obtain ⟨before, j, after, rfl, bad, good⟩ := Program.scan_first h
        refine ⟨k :: before, j, after, rfl, bad, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · exact yes
        · exact good i hi
      · rename_i no
        cases h
        exact ⟨[], k, ks, rfl, .inl ⟨rfl, no⟩, by simp⟩
      · rename_i no
        cases h
        exact ⟨[], k, ks, rfl, .inr ⟨rfl, no⟩, by simp⟩

/-- A failure is that of the first listed property that does not hold, on a step that changes the
state. -/
theorem StepContext.judge_first {s : StepContext} {e f} (h : s.judge e = .ok (some f)) :
    e.source ≠ e.target ∧ ∃ before k after, s.properties = before ++ k :: after ∧
      s.table.breaks e k f ∧ ∀ j ∈ before, s.table.holds j.pred [e.source, e.target] = .ok true := by
  unfold StepContext.judge at h
  split at h
  · cases h
  · rename_i no
    exact ⟨fun same => no (same_iff.mpr same), Program.scan_first h⟩

/-- A step from a state to itself owes nothing, not even to a property that would fault on it. -/
theorem StepContext.judge_stutter (s : StepContext) (v : V) : s.judge ⟨v, v⟩ = .ok none := by
  simp [StepContext.judge, same_iff.mpr rfl]

/-! ## Never both -/

/-- The source of a witness is within the constraints, so its last step is one that is judged. -/
theorem StepContext.Witness.takes {s : StepContext} {before e f} (w : s.Witness before e f) :
    s.Takes e := ⟨path_within w.path w.admitted, w.raw⟩

theorem StepContext.exclusive {s : StepContext} {tr f} (safe : s.Safe) : ¬ s.Violation tr f := by
  unfold StepContext.Violation
  split
  · intro w
    have := safe.2 _ w.takes
    rw [w.fails] at this
    cases this
  · exact id

/-- No model is safe and has a failing step. -/
theorem exclusiveS {g m scope scope' tr f} (safe : SafeS g m scope) :
    ¬ ViolationS g m scope' tr f := by
  rintro ⟨d, hd, bad⟩
  obtain ⟨s, hs, safe⟩ := safe
  cases Except.ok.inj (hs.1.symm.trans hd.1)
  exact StepContext.exclusive safe bad

/-- Nor is it safe and has a failing state. -/
theorem exclusiveS_state {g m scope scope' tr f} (safe : SafeS g m scope) :
    ¬ ViolationC g m scope' tr f := exclusiveC (safeC_of_safeS safe)

/-- A step that is judged and does not satisfy the properties rules out safety, whatever the reason: a
failure or a gap. Neither the constraints nor another step to the target can hide it. -/
theorem StepContext.owed {s : StepContext} {e} (takes : s.Takes e) (bad : s.judge e ≠ .ok none) :
    ¬ s.Safe := fun safe => bad (safe.2 e takes)

/-- An invariant that fails at the target comes first: no step to it is a counterexample. -/
theorem StepContext.invariant_first {s : StepContext} {w before f}
    (bad : s.context.base.sound w = false) : ¬ s.Violation (w :: before) f := by
  unfold StepContext.Violation
  split
  · rename_i e
    cases e
    intro k
    have := k.settled.sound
    rw [bad] at this
    cases this
  · exact id

end F0.V11
