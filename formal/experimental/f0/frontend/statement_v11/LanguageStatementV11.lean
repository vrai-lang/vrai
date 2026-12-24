import AssumeStatementV11
import V11HandleRead
import V11SpecializeRead

/-!
# The v1.1 source statement for every form of the language

Unsigned and experimental. A claim is about a decoded graph and a model as they are written, and its form is a
function of them:

- `source`, `step` and `refine` are the claims of `SourceStatementV11`, `StepStatementV11` and
  `RefineStatementV11`, word for word (`claim_source`, `claim_step`, `claim_refine`).
- `handled` is about a model that binds its effects. It names every binding, and its settings are at the places that
  they have in the source, not in the normal form.
- `generic` is about a model whose file has generic functions or closures. It names every copy that was made, and
  every generic function that has none.

The last two are for a source that `readC` has no meaning for (`apart`). So no source has two forms of a claim
(`claim_form`). A model without states has a claim of `AssumeStatementV11` and none here, and the other way round
(`claim_no_assumptions`). Its outcome is no form of this one, because it is about no state.

Parsing and type checking of the source text are not part of a claim.
-/

namespace LanguageStatementV11
open Surface F0.V11
open F0.Canonical (Coverage)
open F0.Loading (Pending)
open SourceDraft (Setting Scope)
open F0.V11.Handle (Binding BoundH SafeH ViolationH normalize)
open F0.V11.Specialize (Instance BoundG SafeG ViolationG specialize)

/-- What becomes of a model with handlers or with generic functions. -/
abbrev Outcome := SourceStatementV11.Outcome

/-! ## The sources that a normal form is for -/

/-- Neither the reader of v1.1 nor that of models without states has a meaning for the source as it is. -/
def apart (g : Graph) (m : String) : Bool :=
  (readC g m).toOption.isNone && (readA g m).toOption.isNone

/-- The same, and it binds no effect either. -/
def unhandled (g : Graph) (m : String) : Bool := apart g m && (normalize g m).toOption.isNone

/-- The settings of the normal model at their places in the source. None may be missing. -/
def located (n : Handle.Normal) (normal source : List Setting) : Prop := normal.mapM n.locate = some source

/-! ## The claims -/

/-- Model `m` of `g` binds its effects as listed, and with the handlers in place it comes to `out`. A request of
`refines` has no reading here. -/
def Handled (g : Graph) (m : String) (bindings : List Binding) (scope : Scope) (constraints : List Setting)
    (out : Outcome) : Prop :=
  ∃ n c coverage normal limits, apart g m = true ∧ BoundH g m coverage n c ∧ bindings = n.bindings ∧
    SourceStatementV11.Claim n.graph m normal limits [] out ∧
    located n normal.omitted scope.omitted ∧ located n limits constraints

/-- The generic functions of the file have the copies listed, those in `idle` have none, and the model comes to
`out`. Its settings are where they are in the source (`Specialize.settings`). -/
def Generic (g : Graph) (m : String) (instances : List Instance) (idle : List String) (scope : Scope)
    (constraints : List Setting) (pending : List Pending) (out : Outcome) : Prop :=
  ∃ n c coverage, unhandled g m = true ∧ BoundG g m coverage n c ∧ instances = n.instances ∧ idle = n.idle ∧
    SourceStatementV11.Claim n.graph m scope constraints pending out

/-- What a claim says of its source, in one of five forms. -/
inductive Report where
  | source (scope : Scope) (constraints : List Setting) (pending : List Pending) (out : SourceStatementV11.Outcome)
  | step (scope : Scope) (constraints : List Setting) (properties : Option Listing) (pending : List Pending)
      (out : StepStatementV11.Outcome)
  | refine (route : F0.V11.Route) (scope : Scope) (constraints : List Setting) (properties : Option Listing)
      (requests : List (Occurrence × Standing)) (pending : List Request) (out : RefineStatementV11.Outcome)
  | handled (bindings : List Binding) (scope : Scope) (constraints : List Setting) (out : Outcome)
  | generic (instances : List Instance) (idle : List String) (scope : Scope) (constraints : List Setting)
      (pending : List Pending) (out : Outcome)

def Claim (g : Graph) (m : String) : Report → Prop
  | .source scope ks pending out => SourceStatementV11.Claim g m scope ks pending out
  | .step scope ks ps pending out => StepStatementV11.Claim g m scope ks ps pending out
  | .refine route scope ks ps rs pending out => RefineStatementV11.Claim g m route scope ks ps rs pending out
  | .handled bs scope ks out => Handled g m bs scope ks out
  | .generic is idle scope ks pending out => Generic g m is idle scope ks pending out

/-! ## The earlier claims do not change -/

theorem claim_source {g m scope ks pending out} :
    Claim g m (.source scope ks pending out) ↔ SourceStatementV11.Claim g m scope ks pending out := Iff.rfl

theorem claim_step {g m scope ks ps pending out} :
    Claim g m (.step scope ks ps pending out) ↔ StepStatementV11.Claim g m scope ks ps pending out := Iff.rfl

theorem claim_refine {g m route scope ks ps rs pending out} : Claim g m (.refine route scope ks ps rs pending out) ↔
    RefineStatementV11.Claim g m route scope ks ps rs pending out := Iff.rfl

/-! ## One form for each source -/

inductive Form where
  | ordinary | handled | generic
  deriving DecidableEq

def Report.form : Report → Form
  | .source .. | .step .. | .refine .. => .ordinary
  | .handled .. => .handled
  | .generic .. => .generic

theorem isNone_ok {ε α} {x : Except ε α} (h : x.toOption.isNone = true) : ∀ a, x ≠ .ok a := by
  rintro a rfl
  cases h

theorem apart_iff {g m} (h : apart g m = true) : (∀ c, readC g m ≠ .ok c) ∧ ∀ c, readA g m ≠ .ok c := by
  simp only [apart, Bool.and_eq_true] at h
  exact ⟨isNone_ok h.1, isNone_ok h.2⟩

theorem unhandled_iff {g m} (h : unhandled g m = true) : apart g m = true ∧ ∀ n, normalize g m ≠ .ok n := by
  simp only [unhandled, Bool.and_eq_true] at h
  exact ⟨h.1, isNone_ok h.2⟩

/-- An ordinary claim is about a source that `readC` reads. -/
theorem claim_reads {g m r} (h : Claim g m r) (ordinary : r.form = .ordinary) : ∃ c, readC g m = .ok c := by
  cases r with
  | source => exact (SourceStatementV11.claim_slots h).imp fun _ k => k.1
  | step _ _ _ _ out =>
    obtain ⟨_, _, _, v⟩ := h
    cases out with
    | safe => obtain ⟨_, b, _⟩ := v; exact ⟨_, (boundC_of_boundS b).1⟩
    | violation => obtain ⟨c, b, _⟩ := v; exact ⟨c, b.1⟩
    | stepViolation => obtain ⟨_, b, _⟩ := v; exact ⟨_, (boundC_of_boundS b).1⟩
  | refine _ _ _ _ _ _ out =>
    obtain ⟨_, _, _, v⟩ := h
    cases out with
    | safe => obtain ⟨_, b, _⟩ := v; exact ⟨_, (boundC_of_boundS (boundS_of_boundR b)).1⟩
    | violation => obtain ⟨c, b, _⟩ := v; exact ⟨c, b.1⟩
    | stepViolation => obtain ⟨_, b, _⟩ := v; exact ⟨_, (boundC_of_boundS b).1⟩
    | refinementViolation => obtain ⟨_, b, _⟩ := v; exact ⟨_, (boundC_of_boundS (boundS_of_boundR b)).1⟩
  | handled => cases ordinary
  | generic => cases ordinary

/-- **The source decides the form.** No model has claims of two forms. -/
theorem claim_form {g m r s} (a : Claim g m r) (b : Claim g m s) : r.form = s.form := by
  have one : ∀ {r}, Claim g m r → (r.form = .ordinary ∧ ∃ c, readC g m = .ok c) ∨
      (r.form = .handled ∧ (∀ c, readC g m ≠ .ok c) ∧ ∃ n, normalize g m = .ok n) ∨
      (r.form = .generic ∧ (∀ c, readC g m ≠ .ok c) ∧ ∀ n, normalize g m ≠ .ok n) := by
    intro r h
    cases r with
    | source => exact .inl ⟨rfl, claim_reads h rfl⟩
    | step => exact .inl ⟨rfl, claim_reads h rfl⟩
    | refine => exact .inl ⟨rfl, claim_reads h rfl⟩
    | handled =>
      obtain ⟨n, _, _, _, _, no, bound, _⟩ := h
      exact .inr (.inl ⟨rfl, (apart_iff no).1, n, bound.normal⟩)
    | generic =>
      obtain ⟨_, _, _, no, _⟩ := h
      have := unhandled_iff no
      exact .inr (.inr ⟨rfl, (apart_iff this.1).1, this.2⟩)
  rcases one a with ⟨e, c, r⟩ | ⟨e, no, n, r⟩ | ⟨e, no, r⟩ <;>
    rcases one b with ⟨e', c', r'⟩ | ⟨e', no', n', r'⟩ | ⟨e', no', r'⟩ <;>
    first
      | exact e.trans e'.symm
      | exact absurd r (no' _)
      | exact absurd r' (no _)
      | exact absurd r (r' _)
      | exact absurd r' (r _)

/-- **A model without states has no claim here**, whatever its form, and a model with one here has none there. -/
theorem claim_no_assumptions {g m as xs out r} (h : AssumeStatementV11.Claim g m as xs out) : ¬ Claim g m r := by
  intro k
  obtain ⟨a, d, _⟩ := id h
  have none := AssumeStatementV11.claim_no_states h
  cases r with
  | source => exact none.1 _ _ _ _ k
  | step => exact none.2.1 _ _ _ _ _ k
  | refine => exact none.2.2 _ _ _ _ _ _ _ k
  | handled =>
    obtain ⟨_, _, _, _, _, no, _⟩ := k
    exact (apart_iff no).2 _ d.read
  | generic =>
    obtain ⟨_, _, _, no, _⟩ := k
    exact (apart_iff (unhandled_iff no).1).2 _ d.read

/-! ## What the two new forms say of the source -/

/-- The verdict on the source as it is written. -/
def HandledVerdict (g : Graph) (m : String) (scope : Coverage) : Outcome → Prop
  | .safe => SafeH g m scope
  | .violation tr f => ViolationH g m scope tr f

def GenericVerdict (g : Graph) (m : String) (scope : Coverage) : Outcome → Prop
  | .safe => SafeG g m scope
  | .violation tr f => ViolationG g m scope tr f

theorem verdict_scope {g m scope c out} (v : SourceStatementV11.Verdict g m scope out) (read : readC g m = .ok c) :
    c.base.scope = scope := by
  cases out with
  | safe => obtain ⟨_, b, _⟩ := v; cases Except.ok.inj (read.symm.trans b.1); exact b.2
  | violation => obtain ⟨_, b, _⟩ := v; cases Except.ok.inj (read.symm.trans b.1); exact b.2

/-- **The claim is `SafeH` or `ViolationH` of the source.** A claim that omits nothing has the full scope. -/
theorem handled_verdict {g m bs scope ks out} (h : Handled g m bs scope ks out) :
    ∃ coverage, HandledVerdict g m coverage out ∧ (scope = .Full → coverage = .full) := by
  obtain ⟨n, c, coverage, normal, limits, _, bound, _, inner, omits, _⟩ := h
  obtain ⟨plan, fs, d, v⟩ := id inner
  have same := verdict_scope v bound.read
  refine ⟨coverage, ?_, ?_⟩
  · rw [← same] at v
    cases out with
    | safe => exact (Handle.safeH_normal bound).mpr v
    | violation => exact (Handle.violationH_normal bound).mpr v
  · rintro rfl
    have none : normal.omitted = [] := by
      unfold located at omits
      cases e : normal.omitted with
      | nil => rfl
      | cons x xs =>
        rw [e] at omits
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at omits
        obtain ⟨_, _, _, _, k⟩ := omits
        cases k
    have full := verdict_scope (SourceStatementV11.recover_full inner none).2 bound.read
    have at_ := bound.scope
    rw [full] at at_
    exact (Option.some.inj at_).symm

/-- So with nothing omitted every entry of the source model is read, or it is a binding that is in place. -/
theorem handled_full {g m bs ks out} (h : Handled g m bs .Full ks out) : HandledVerdict g m .full out ∧
    ∃ n f x w, Handle.Normalizes g m n f x w ∧ bs = n.bindings ∧ ∀ (i : Nat) e, x.entries[i]? = some e →
      (∃ j : Nat, n.kept[j]? = some i ∧ n.entries[j]? = some e) ∨ ∃ b ∈ bs, b.position = i ∧ Handle.Binds e b := by
  obtain ⟨coverage, v, full⟩ := handled_verdict h
  cases full rfl
  obtain ⟨n, c, _, _, _, _, bound, rfl, _⟩ := h
  obtain ⟨f, x, w, k⟩ := Handle.normalizes_iff.mp bound.normal
  refine ⟨v, n, f, x, w, k, rfl, fun i e at_ => ?_⟩
  rcases Handle.accounted k at_ with ⟨_, a⟩ | ⟨_, _, a⟩
  · exact .inl a
  · exact .inr a

/-- **The claim is `SafeG` or `ViolationG` of the source.** -/
theorem generic_verdict {g m is idle scope ks pending out} (h : Generic g m is idle scope ks pending out) :
    ∃ coverage, GenericVerdict g m coverage out ∧ (scope = .Full → coverage = .full) := by
  obtain ⟨n, c, coverage, _, bound, _, _, inner⟩ := h
  obtain ⟨plan, fs, d, v⟩ := id inner
  have same := (verdict_scope v bound.read).symm.trans bound.scope
  refine ⟨coverage, ?_, ?_⟩
  · rw [same] at v
    cases out with
    | safe => exact (Specialize.safeG_normal bound.normal).mpr v
    | violation => exact (Specialize.violationG_normal bound.normal).mpr v
  · rintro rfl
    exact bound.scope.symm.trans (verdict_scope (SourceStatementV11.recover_full inner rfl).2 bound.read)

/-! ## A claim can choose nothing -/

theorem omitted_inj {a b : Scope} (h : a.omitted = b.omitted) : a = b := by
  cases a <;> cases b <;> simp_all [Scope.omitted]

/-- The bindings, the scope and the constraints are functions of the source. -/
theorem handled_fixed {g m bs bs' scope scope' ks ks' out out'} (a : Handled g m bs scope ks out)
    (b : Handled g m bs' scope' ks' out') : bs = bs' ∧ scope = scope' ∧ ks = ks' := by
  obtain ⟨n, c, _, _, _, _, bound, rfl, inner, omits, limits⟩ := a
  obtain ⟨n', c', _, _, _, _, bound', rfl, inner', omits', limits'⟩ := b
  obtain ⟨rfl, rfl, _⟩ := bound.unique bound'
  obtain ⟨rfl, rfl, _⟩ := SourceStatementV11.claim_constraints inner inner'
  exact ⟨rfl, omitted_inj (Option.some.inj (omits.symm.trans omits')), Option.some.inj (limits.symm.trans limits')⟩

/-- So are the copies, the idle functions, the scope, the constraints and the open requests. -/
theorem generic_fixed {g m is is' idle idle' scope scope' ks ks' pending pending' out out'}
    (a : Generic g m is idle scope ks pending out) (b : Generic g m is' idle' scope' ks' pending' out') :
    is = is' ∧ idle = idle' ∧ scope = scope' ∧ ks = ks' ∧ pending = pending' := by
  obtain ⟨n, c, _, _, bound, rfl, rfl, inner⟩ := a
  obtain ⟨n', c', _, _, bound', rfl, rfl, inner'⟩ := b
  obtain ⟨rfl, rfl, _⟩ := bound.unique bound'
  exact ⟨rfl, rfl, SourceStatementV11.claim_constraints inner inner'⟩

/-- No model has both outcomes. -/
theorem handled_exclusive {g m bs bs' scope scope' ks ks' tr f} (a : Handled g m bs scope ks .safe) :
    ¬ Handled g m bs' scope' ks' (.violation tr f) := by
  intro b
  obtain ⟨_, v, _⟩ := handled_verdict a
  obtain ⟨_, w, _⟩ := handled_verdict b
  exact Handle.exclusiveH v w

theorem generic_exclusive {g m is is' idle idle' scope scope' ks ks' pending pending' tr f}
    (a : Generic g m is idle scope ks pending .safe) :
    ¬ Generic g m is' idle' scope' ks' pending' (.violation tr f) := by
  intro b
  obtain ⟨_, v, _⟩ := generic_verdict a
  obtain ⟨_, w, _⟩ := generic_verdict b
  exact Specialize.exclusiveG v w

/-! ## Claims from proofs -/

/-- What the source must be asked before a proof about the normal form is a claim. The kernel evaluates it. -/
def describesH (n : Handle.Normal) (bindings : List Binding) (normal scope : Scope)
    (limits constraints : List Setting) : Bool :=
  decide (bindings = n.bindings) && decide (normal.omitted.mapM n.locate = some scope.omitted) &&
    decide (limits.mapM n.locate = some constraints)

theorem handled {g m bs scope ks n c coverage normal limits pending out} (no : apart g m = true)
    (bound : BoundH g m coverage n c) (d : describesH n bs normal scope limits ks = true)
    (inner : SourceStatementV11.Claim n.graph m normal limits pending out) (closed : pending = []) :
    Claim g m (.handled bs scope ks out) := by
  subst closed
  simp only [describesH, Bool.and_eq_true, decide_eq_true_eq] at d
  exact ⟨n, c, coverage, normal, limits, no, bound, d.1.1, inner, d.1.2, d.2⟩

theorem generic {g m is idle n c coverage scope ks pending out} (no : unhandled g m = true)
    (bound : BoundG g m coverage n c) (copies : is = n.instances) (unused : idle = n.idle)
    (inner : SourceStatementV11.Claim n.graph m scope ks pending out) :
    Claim g m (.generic is idle scope ks pending out) := ⟨n, c, coverage, no, bound, copies, unused, inner⟩

end LanguageStatementV11
