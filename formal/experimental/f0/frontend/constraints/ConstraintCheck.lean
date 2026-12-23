import ConstraintSafe
import ExpandedCheck

/-! Kernel checks of a constrained closure or trace. States, hints and traces
are untrusted data. The conclusion names the graph, model and coverage only. -/

namespace F0.Constrained
open SourceSem
open SourceDraft (Constraint stateIn edgeIn allowed)

def policy := "constrained-finite/1"

/-- States come in groups, so that a hint reaches one in few steps. -/
abbrev Table := List (List Val)

/-- Where an admitted state is in the table, or `none` for an excluded one. -/
abbrev Hint := Option (Nat × Nat)

/-- Untrusted evidence, tied to one policy, its omissions and its constraints. -/
structure Witness where
  policy : String
  omitted : List (String × Nat)
  constraints : List SourceDraft.Setting
  states : Table
  failure : Option Failure

def aligned {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => p a b && aligned p as bs
  | _, _ => false

private theorem aligned_all {α β : Type} {p : α → β → Bool} {q : α → Prop}
    (h : ∀ a b, p a b = true → q a) : ∀ {as bs}, aligned p as bs = true → ∀ a ∈ as, q a
  | [], _, _ => by simp
  | _::_, [], e => by cases e
  | a::as, b::bs, e => by
    simp only [aligned, Bool.and_eq_true] at e
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h _ _ e.1
    · exact aligned_all h e.2 x hx

def at? (t : Table) (h : Nat × Nat) : Option Val := (t[h.1]?).bind (·[h.2]?)

/-- One start or raw successor: admitted and in the table, or excluded with
every invariant holding. -/
def bounded (c : Base) (t : Table) (r : Val → Res Bool) (v : Val) : Hint → Bool
  | some h => decide (r v = .ok true) && decide (at? t h = some v)
  | none => decide (r v = .ok false) && decide (invariants c v = .ok none)

def startsOk (c : Context) (t : Table) (hints : List Hint) : Bool :=
  !c.filters.isEmpty && aligned (bounded c.base t (stateIn c.filters)) c.base.starts hints &&
    c.base.starts.any fun v => decide (stateIn c.filters v = .ok true)

def stateOk (c : Context) (t : Table) (v : Val) (hints : List Hint) : Bool :=
  decide (diagnostic c.base v = .ok none) &&
    aligned (bounded c.base t (edgeIn c.filters v)) (edges c.base v) hints

private def Sound (c : Base) (t : Table) (v : Val) (r : Res Bool) : Prop :=
  Boundary c v r ∧ (r = .ok true → ∃ g ∈ t, v ∈ g)

private theorem bounded_sound {c t r v h} (ok : bounded c t r v h = true) : Sound c t v (r v) := by
  cases h with
  | none =>
    simp only [bounded, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨.inr ok, fun e => by rw [ok.1] at e; cases e⟩
  | some h =>
    simp only [bounded, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨.inl ok.1, fun _ => ?_⟩
    obtain ⟨g,hg,hv⟩ := Option.bind_eq_some_iff.mp ok.2
    exact ⟨g,List.mem_of_getElem? hg,List.mem_of_getElem? hv⟩

theorem closed {c : Context} {t starts} (first : startsOk c t starts = true)
    (rest : ∀ g ∈ t, ∀ v ∈ g, ∃ hints, stateOk c t v hints = true) : c.SafeC := by
  simp only [startsOk, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at first
  obtain ⟨⟨some,starts⟩,admitted⟩ := first
  have start := aligned_all (fun _ _ => bounded_sound) starts
  have step : ∀ g ∈ t, ∀ v ∈ g, diagnostic c.base v = .ok none ∧
      ∀ w ∈ edges c.base v, Sound c.base t w (edgeIn c.filters v w) := by
    intro g hg v hv
    obtain ⟨hints,ok⟩ := rest g hg v hv
    simp only [stateOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨ok.1, aligned_all (fun _ _ => bounded_sound) ok.2⟩
  have inside : ∀ v, Within c.base c.filters v → ∃ g ∈ t, v ∈ g := by
    intro v h
    induction h with
    | start h ok => exact (start _ h).2 ok
    | step _ e ok ih =>
      obtain ⟨g,hg,hv⟩ := ih
      exact ((step g hg _ hv).2 _ e).2 ok
  unfold Context.SafeC
  split
  · rename_i e
    simp [e] at some
  · refine ⟨admitted, fun v hv => (start v hv).1, fun v hv => ?_⟩
    obtain ⟨g,hg,mem⟩ := inside v hv
    exact ⟨(step g hg v mem).1, fun w hw => ((step g hg v mem).2 w hw).1⟩

def check (g : Surface.Graph) (m : String) (test : Context → Bool) : Bool :=
  match read g m with
  | .error _ => false
  | .ok c => test c

theorem checked {g m test} (ok : check g m test = true) : ∃ c, read g m = .ok c ∧ test c = true := by
  unfold check at ok
  split at ok <;> try contradiction
  exact ⟨_,by assumption,ok⟩

/-- The policy, the coverage, the omissions and the constraint occurrences are
recomputed from the source. A witness only repeats them. -/
def header (scope : Canonical.Coverage) (w : Witness) (c : Context) : Bool :=
  decide (c.base.coverage = scope) && w.policy == policy &&
  decide (w.omitted = Frontend.Expanded.omitted c.base.plan) &&
  decide (w.constraints = c.filters.map (·.setting))

/-- Group `k` of the table, in one kernel check. -/
def group (g : Surface.Graph) (m : String) (t : Table) (k : Nat) (hints : List (List Hint)) : Bool :=
  check g m fun c => aligned (stateOk c t) (t[k]?.getD []) hints

/-- The first `n` groups are closed. Each may be checked in its own module. -/
def Upto (g : Surface.Graph) (m : String) (t : Table) : Nat → Prop
  | 0 => True
  | n+1 => Upto g m t n ∧ ∃ hints, group g m t n hints = true

theorem Upto.zero {g m t} : Upto g m t 0 := trivial

theorem Upto.next {g m t n hints} (h : Upto g m t n) (ok : group g m t n hints = true) :
    Upto g m t (n+1) := ⟨h,hints,ok⟩

private theorem Upto.at {g m t} : ∀ {n k}, Upto g m t n → k < n → ∃ hints, group g m t k hints = true
  | n+1, k, h, lt => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact h.1.at lt
    · exact h.2

def base (g : Surface.Graph) (m : String) (scope : Canonical.Coverage) (w : Witness)
    (starts : List Hint) : Bool :=
  check g m fun c => header scope w c && w.failure.isNone && startsOk c w.states starts

theorem closure {g m scope w starts n} (first : base g m scope w starts = true)
    (rest : Upto g m w.states n) (size : w.states.length = n) : SafeC g m scope := by
  obtain ⟨c,r,ok⟩ := checked first
  simp only [header, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨c,⟨r,ok.1.1.1.1.1⟩,closed ok.2 ?_⟩
  intro s hs v hv
  obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨hints,h⟩ := rest.at (size ▸ lt)
  obtain ⟨d,e,h⟩ := checked h
  cases r.symm.trans e
  simp only [List.getElem?_eq_getElem lt, Option.getD_some] at h
  exact aligned_all (q := fun v => ∃ hints, stateOk c w.states v hints = true)
    (fun _ hints ok => ⟨hints,ok⟩) h v hv

def legal (c : Context) : List Val → Bool
  | [] => false
  | [v] => decide (v ∈ c.base.starts) && decide (stateIn c.filters v = .ok true)
  | w::v::vs => legal c (v::vs) && decide (w ∈ edges c.base v) &&
      decide (edgeIn c.filters v w = .ok true)

private theorem legal_sound {c : Context} : ∀ {tr}, legal c tr = true →
    path c.base tr ∧ allowed c.filters tr
  | [], h => by cases h
  | [_], h => by simpa [legal, path, allowed] using h
  | _::_::_, h => by
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p,a⟩ := legal_sound h.1.1
    exact ⟨⟨p,h.1.2⟩,h.2,a⟩

/-- Replay a trace, final state first, with one check for the whole of it. -/
def trace (g : Surface.Graph) (m : String) (scope : Canonical.Coverage) (w : Witness) : Bool :=
  check g m fun c => header scope w c && !c.filters.isEmpty &&
    match w.states.flatten, w.failure with
    | v::vs, some f => certain f && legal c (v::vs) &&
        vs.all (fun x => decide (diagnostic c.base x = .ok none)) &&
        decide (diagnostic c.base v = .ok (some f))
    | _, _ => false

theorem violation {g m scope w f} (ok : trace g m scope w = true) (failure : w.failure = some f) :
    ViolationC g m scope w.states.flatten f := by
  obtain ⟨c,r,ok⟩ := checked ok
  simp only [header, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨c,⟨r,ok.1.1.1.1.1⟩,?_⟩
  have some := ok.1.2
  have run := ok.2
  rw [failure] at run
  split at run <;> try contradiction
  rename_i v vs f' e ef
  cases ef
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at run
  rw [e]
  unfold Context.ViolationC
  split
  · rename_i e
    simp [e] at some
  · contradiction
  · rename_i eq
    cases eq
    have l := legal_sound run.1.1.2
    exact ⟨run.1.1.1,l.1,l.2,run.1.2,run.2⟩

/-- A small closure in one check, for the controls. -/
def whole (g : Surface.Graph) (m : String) (scope : Canonical.Coverage) (w : Witness)
    (starts : List Hint) (hints : List (List (List Hint))) : Bool :=
  base g m scope w starts && decide (w.states.length = hints.length) &&
    hints.zipIdx.all fun (hs,k) => group g m w.states k hs

theorem whole_sound {g m scope w starts hints} (ok : whole g m scope w starts hints = true) :
    SafeC g m scope := by
  simp only [whole, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have upto : ∀ n ≤ hints.length, Upto g m w.states n := by
    intro n
    induction n with
    | zero => exact fun _ => trivial
    | succ n ih =>
      intro le
      refine ⟨ih (Nat.le_of_succ_le le), hints[n], ok.2 (hints[n],n) ?_⟩
      exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem le)
  exact closure ok.1.1 (upto _ (Nat.le_refl _)) ok.1.2

end F0.Constrained
