import ConstraintRead
import Projection
import CanonicalEngines

/-! Safety within checked state constraints. -/

namespace F0.Constrained
open SourceSem
open SourceDraft (Constraint stateIn edgeIn allowed)

/-- States the constraints let in, along steps they let in. -/
inductive Within (c : Base) (ks : List Constraint) : Val → Prop where
  | start : v ∈ c.starts → stateIn ks v = .ok true → Within c ks v
  | step : Within c ks v → w ∈ edges c v → edgeIn ks v w = .ok true → Within c ks w

/-- A constraint lets a state in, or excludes a state on which every invariant
holds. A fault or a gap does neither. -/
def Boundary (c : Base) (v : Val) (r : Res Bool) : Prop :=
  r = .ok true ∨ (r = .ok false ∧ invariants c v = .ok none)

/-- `diagnostic` and `edges` read the raw transition. A state whose successors
are all excluded is no deadlock, and one without successors still is. -/
def Filtered (c : Base) (ks : List Constraint) : Prop :=
  (∃ v ∈ c.starts, stateIn ks v = .ok true) ∧
  (∀ v ∈ c.starts, Boundary c v (stateIn ks v)) ∧
  ∀ v, Within c ks v → diagnostic c v = .ok none ∧
    ∀ w ∈ edges c v, Boundary c w (edgeIn ks v w)

def Context.SafeC (c : Context) : Prop :=
  match c.filters with
  | [] => c.base.Safe
  | _ :: _ => Filtered c.base c.filters

/-- A trace of the raw transition, final state first. -/
def path (c : Base) : List Val → Prop
  | [] => False
  | [v] => v ∈ c.starts
  | w :: v :: vs => path c (v :: vs) ∧ w ∈ edges c v

/-- The signed evaluator computes every binder domain of a quantifier before any
body, so it can fault where the engine stops first. A fault still rules out
safety, but it is no counterexample here. -/
def certain : Failure → Bool
  | .stepFault | .predicateFault _ => false
  | .predicateFalse _ | .deadlock => true

/-- Only a trace the constraints let in whole is a counterexample. -/
def Context.ViolationC (c : Context) (tr : List Val) (f : Failure) : Prop :=
  match c.filters, tr with
  | [], _ => c.base.Violation tr f
  | _ :: _, [] => False
  | _ :: _, w :: rest => certain f = true ∧ path c.base (w :: rest) ∧ allowed c.filters (w :: rest) ∧
      (∀ v ∈ rest, diagnostic c.base v = .ok none) ∧ diagnostic c.base w = .ok (some f)

def Bound (g : Surface.Graph) (m : String) (scope : Canonical.Coverage) (c : Context) : Prop :=
  read g m = .ok c ∧ c.base.coverage = scope

def SafeC (g : Surface.Graph) (m : String) (scope : Canonical.Coverage) : Prop :=
  ∃ c, Bound g m scope c ∧ c.SafeC

def ViolationC (g : Surface.Graph) (m : String) (scope : Canonical.Coverage)
    (tr : List Val) (f : Failure) : Prop :=
  ∃ c, Bound g m scope c ∧ c.ViolationC tr f

/-! ### Without constraints -/

private theorem prepare_plain {g m p} (h : Loading.prepare g m = .ok p) :
    prepare g m = .ok (p,[]) := by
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
        obtain ⟨_,items',x,hi',hx,ok,_⟩ := Frontend.exact_view hq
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
  simp only [hi,hm,empty,whole]

theorem attach_some {c : Base} {f fs ks} (h : List.mapM (attach c) (f::fs) = .ok ks) : ks ≠ [] := by
  simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first | contradiction | (cases h; simp) | split at h

/-- The constrained reader yields no filters exactly on the canonical reads. -/
theorem read_plain {g m c} : read g m = .ok ⟨c,[]⟩ ↔ Canonical.read g m = .ok c := by
  constructor
  · intro h
    unfold read at h
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    · cases e : Canonical.read g m with
      | error => simp [e, Except.map] at h
      | ok d =>
        simp only [e, Except.map, Except.ok.injEq, Context.mk.injEq] at h
        rw [h.1]
    · split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i ks e
      cases h
      exact absurd rfl (attach_some e)
  · intro h
    have whole := h
    unfold Canonical.read at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i identity
    split at h <;> try contradiction
    rename_i p hp
    unfold read
    dsimp only
    rw [ite_eq_right identity, prepare_plain hp]
    simp only [whole, Except.map]

/-- With no constraints, `SafeC` is the canonical unconstrained safety. -/
theorem unconstrained {g m scope} :
    (∃ c, Bound g m scope c ∧ c.filters = [] ∧ c.SafeC) ↔ Canonical.Safe g m scope := by
  constructor
  · rintro ⟨⟨c,ks⟩,⟨r,s⟩,rfl,safe⟩
    exact ⟨c,⟨read_plain.mp r,s⟩,safe⟩
  · rintro ⟨c,⟨r,s⟩,safe⟩
    exact ⟨⟨c,[]⟩,⟨read_plain.mpr r,s⟩,rfl,safe⟩

theorem canonical_safe {g m scope} (h : Canonical.Safe g m scope) : SafeC g m scope := by
  obtain ⟨c,b,_,safe⟩ := unconstrained.mpr h
  exact ⟨c,b,safe⟩

theorem safeC_iff {g m scope c} (h : Bound g m scope c) : SafeC g m scope ↔ c.SafeC := by
  constructor
  · rintro ⟨d,hd,p⟩
    cases hd.1.symm.trans h.1
    exact p
  · exact fun p => ⟨c,h,p⟩

/-- The canonical predicate and `SafeC` agree wherever the canonical reader
gives a context at all. -/
theorem reduction {g m scope c} (h : Canonical.Bound g m scope c) :
    SafeC g m scope ↔ Canonical.Safe g m scope :=
  (safeC_iff (c := ⟨c,[]⟩) ⟨read_plain.mpr h.1,h.2⟩).trans (Canonical.safe_iff h).symm

/-- The nonempty rule is not a second meaning: with nothing to filter it asks
for the same clean states, and for a start. Canonical verdicts carry over. -/
theorem filtered_nil {c : Base} (safe : c.Safe) (start : c.starts ≠ []) : Filtered c [] := by
  have reached : ∀ v, Within c [] v → Canonical.Reached c v := by
    intro v h
    induction h with
    | start h => exact .start h
    | step _ e _ ih =>
      rw [edges_canonical (safe _ ih)] at e
      exact .step ih e
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ start
  exact ⟨⟨v,hv,rfl⟩, fun _ _ => .inl rfl, fun v h =>
    ⟨diagnostic_canonical (safe v (reached v h)), fun _ _ => .inl rfl⟩⟩

theorem nil_filtered {c : Base} (h : Filtered c [])
    (known : ∀ v, Canonical.Reached c v → ∃ f, c.diagnostic v = .ok f) : c.Safe := by
  have within : ∀ v, Canonical.Reached c v → Within c [] v := by
    intro v r
    induction r with
    | start h => exact .start h rfl
    | step r e ih =>
      obtain ⟨_,k⟩ := known _ r
      exact .step ih (by rw [edges_canonical k]; exact e) rfl
  intro v r
  obtain ⟨f,k⟩ := known v r
  rw [k, ← diagnostic_canonical k, (h.2.2 v (within v r)).1]

/-! ### What a constraint cannot do -/

/-- C1: an excluded start that breaks an invariant rules out safety. -/
theorem hidden_start {c : Context} {v} (some : c.filters ≠ []) (start : v ∈ c.base.starts)
    (out : stateIn c.filters v ≠ .ok true) (bad : invariants c.base v ≠ .ok none) : ¬ c.SafeC := by
  intro h
  unfold Context.SafeC at h
  split at h
  · contradiction
  · exact (h.2.1 v start).elim out fun x => bad x.2

theorem no_start {c : Context} (some : c.filters ≠ [])
    (out : ∀ v ∈ c.base.starts, stateIn c.filters v ≠ .ok true) : ¬ c.SafeC := by
  intro h
  unfold Context.SafeC at h
  split at h
  · contradiction
  · obtain ⟨v,hv,ok⟩ := h.1
    exact out v hv ok

/-- An admitted state that is not clean rules out safety, a gap included. -/
theorem unclean {c : Context} {v} (some : c.filters ≠ []) (inside : Within c.base c.filters v)
    (bad : diagnostic c.base v ≠ .ok none) : ¬ c.SafeC := by
  intro h
  unfold Context.SafeC at h
  split at h
  · contradiction
  · exact bad (h.2.2 v inside).1

/-- Any failure at an admitted state, a raw deadlock included, rules out safety. -/
theorem failing {c : Context} {v f} (some : c.filters ≠ []) (inside : Within c.base c.filters v)
    (bad : diagnostic c.base v = .ok (.some f)) : ¬ c.SafeC :=
  unclean some inside (by rw [bad]; nofun)

/-- C1 at a successor: an excluded one must satisfy the invariants as well. -/
theorem hidden_successor {c : Context} {v w} (some : c.filters ≠ [])
    (inside : Within c.base c.filters v) (next : w ∈ edges c.base v)
    (out : edgeIn c.filters v w ≠ .ok true) (bad : invariants c.base w ≠ .ok none) :
    ¬ c.SafeC := by
  intro h
  unfold Context.SafeC at h
  split at h
  · contradiction
  · exact ((h.2.2 v inside).2 w next).elim out fun x => bad x.2

theorem path_within {c : Base} {ks} : ∀ {v vs}, path c (v::vs) → allowed ks (v::vs) →
    Within c ks v
  | _, [], p, a => .start p a
  | _, _::_, p, a => .step (path_within p.1 a.2) p.2 a.1

/-- No model has both verdicts. -/
theorem exclusive {c : Context} {tr f} (some : c.filters ≠ []) (bad : c.ViolationC tr f) :
    ¬ c.SafeC := by
  unfold Context.ViolationC at bad
  split at bad
  · contradiction
  · exact bad.elim
  · exact failing some (path_within bad.2.1 bad.2.2.1) bad.2.2.2.2

end F0.Constrained
