import RefineStatementV11
import V11Compose
import V11LinkImports

/-!
# The v1.1 source statement for composed models

Unsigned and experimental. `RefineStatementV11.Claim` has no meaning for a source with generic functions or
handlers. The claim here is one about the source: it says that the one normal form of `V11Compose` has a claim of
`RefineStatementV11`, and everything that it names is at its place in the source. It also lists what the passes used
up: the bindings of the handlers, with their places, and the generic functions that no call asks for, about which
nothing is claimed.

Where no pass has anything to do, the two claims say the same (`claim_plain`).

`ImportClaim` is the claim for a source with imports, an inherited model or a shared handler. It is a `Claim` about
the one file of `V11LinkImports`, with the place in the source of everything in that file.
-/

namespace ComposeStatementV11
open Surface F0.V11
open F0.V11.Compose
open F0.V11.Handle (Binding Binds Selected isBinding)
open SourceDraft (Setting Scope)
open RefineStatementV11 (Outcome Verdict)

/-! ## Places in the source -/

/-- An omission is a setting, or a list of requests with an open one. -/
def omissionAt (n : Normal) (s : Setting) : Option Setting :=
  if s.1 == "refines" then (n.position s.2).map ("refines", ·) else n.setting s

def scopeAt (n : Normal) : Scope → Option Scope
  | .Full => some .Full
  | .Projected x xs => do return .Projected (← omissionAt n x) (← xs.mapM (omissionAt n))

def listingAt (n : Normal) : Option Listing → Option (Option Listing)
  | none => some none
  | some l => (n.setting ("step_properties", l.position)).map fun s => some { l with position := s.2 }

def standingAt (n : Normal) (r : Occurrence × Standing) : Option (Occurrence × Standing) :=
  (n.request r.1).map (·, r.2)

def requestAt (n : Normal) (q : Request) : Option Request :=
  (n.request q.at_).map fun k => { q with at_ := k, pending := { q.pending with position := k.position } }

def outcomeAt (n : Normal) : Outcome → Option Outcome
  | .refinementViolation tr f => (n.failure f).map (.refinementViolation tr)
  | o => some o

/-- What a claim about the normal form names, and the same in the places of the source. -/
structure Placed (n : Normal) (scope scope' : Scope) (ks ks' : List Setting) (ps ps' : Option Listing)
    (rs rs' : List (Occurrence × Standing)) (pending pending' : List Request) (out out' : Outcome) : Prop where
  scope : scopeAt n scope = some scope'
  constraints : ks.mapM n.setting = some ks'
  properties : listingAt n ps = some ps'
  requests : rs.mapM (standingAt n) = some rs'
  pending : pending.mapM (requestAt n) = some pending'
  outcome : outcomeAt n out = some out'

/-- The claim. `idle` are the generic functions that no call asks for, and `bindings` the handlers in place. -/
def Claim (g : Graph) (m : String) (route : Route) (idle : List String) (bindings : List Binding) (scope : Scope)
    (constraints : List Setting) (properties : Option Listing) (requests : List (Occurrence × Standing))
    (pending : List Request) (out : Outcome) : Prop :=
  ∃ n c coverage, BoundQ g m route coverage n c ∧ idle = n.generic.idle ∧ bindings = n.bindings ∧
    ∃ scope₀ ks₀ ps₀ rs₀ pending₀ out₀,
      RefineStatementV11.Claim n.graph m route scope₀ ks₀ ps₀ rs₀ pending₀ out₀ ∧
        Placed n scope₀ scope ks₀ constraints ps₀ properties rs₀ requests pending₀ pending out₀ out

/-! ## The claim is about the source -/

/-- **Every entry of the source is accounted for.** It is a binding that the claim lists, at its place, or it is one
entry of the model that was read, and never both. The entries that were read are in their order. -/
theorem claim_entries {g m route idle bindings scope ks ps rs pending out f x}
    (h : Claim g m route idle bindings scope ks ps rs pending out) (one : Selected g m f x) :
    ∃ n f' y, compose g m = .ok n ∧ bindings = n.bindings ∧ Selected n.graph m f' y ∧ Conserved n x y := by
  obtain ⟨n, c, _, b, _, e, _⟩ := h
  obtain ⟨f', y, there, k⟩ := conserved b.normal one
  exact ⟨n, f', y, b.normal, e, there, k⟩

/-- Every constraint of a claim is a setting of that name in the source, where bindings have moved the entries. -/
theorem claim_constraints {g m route idle bindings scope ks ps rs pending out f x}
    (h : Claim g m route idle bindings scope ks ps rs pending out) (one : Selected g m f x) (bound : bindings ≠ []) :
    ∀ s ∈ ks, ∃ key v span, x.entries[s.2]? = some (.set key v span) ∧ key.text = s.1 := by
  obtain ⟨n, c, _, b, _, rfl, _, _, _, _, _, _, _, p⟩ := h
  intro s ms
  obtain ⟨s₀, _, e⟩ := Handle.mapM_some p.constraints s ms
  rcases (setting_source b.normal one e).2.2 with none | there
  · exact absurd (by simp [Normal.bindings, none]) bound
  · exact there

/-- And so is the setting of the step properties. -/
theorem claim_properties {g m route idle bindings scope ks l rs pending out f x}
    (h : Claim g m route idle bindings scope ks (some l) rs pending out) (one : Selected g m f x)
    (bound : bindings ≠ []) :
    ∃ key v span, x.entries[l.position]? = some (.set key v span) ∧ key.text = "step_properties" := by
  obtain ⟨n, c, _, b, _, rfl, _, _, ps₀, _, _, _, _, p⟩ := h
  have e := p.properties
  cases ps₀ with
  | none => cases e
  | some l₀ =>
    obtain ⟨⟨k, i⟩, at_, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨name, _, source⟩ := setting_source b.normal one at_
    rcases source with none | there
    · exact absurd (by simp [Normal.bindings, none]) bound
    · exact name ▸ there

theorem mapM_each {α β} {f : α → Option β} : ∀ {xs : List α} {ys}, xs.mapM f = some ys →
    ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, _, _, h => by cases h
  | x :: xs, ys, h, z, mz => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, one, zs, more, rfl⟩ := h
    rcases List.mem_cons.mp mz with rfl | mz
    · exact ⟨y, List.mem_cons_self, one⟩
    · obtain ⟨u, mu, e⟩ := mapM_each more z mz
      exact ⟨u, List.mem_cons_of_mem _ mu, e⟩

/-- **Every request of a claim is one that the source writes**, at that place of that list. An open one has the
spec, the map and the span that are written there. -/
theorem claim_requests {g m route idle bindings scope ks ps rs pending out f x}
    (h : Claim g m route idle bindings scope ks ps rs pending out) (one : Selected g m f x) (bound : bindings ≠ []) :
    (∀ r ∈ rs, ∃ list span w, x.entries[r.1.position]? = some (.refines list span) ∧ list[r.1.index]? = some w) ∧
      ∀ q ∈ pending, ∃ list span, x.entries[q.at_.position]? = some (.refines list span) ∧
        list[q.at_.index]? = some q.written := by
  obtain ⟨n, c, _, b, _, rfl, _, _, _, rs₀, pending₀, _, ⟨_, _, d, _⟩, p⟩ := h
  obtain ⟨qs, read, _, places, sub⟩ := RefineStatementV11.claim_requests d
  have handled : n.handled.isSome = true := by
    cases e : n.handled with
    | some => rfl
    | none => exact absurd (by simp [Normal.bindings, e]) bound
  constructor
  · intro r mr
    obtain ⟨r₀, mr₀, e⟩ := Handle.mapM_some p.requests r mr
    obtain ⟨k, at_, rfl⟩ := Option.map_eq_some_iff.mp e
    have : r₀.1 ∈ qs.map (·.at_) := places ▸ List.mem_map.mpr ⟨r₀, mr₀, rfl⟩
    obtain ⟨q, mq, same⟩ := List.mem_map.mp this
    obtain ⟨list, span, entry, written⟩ := request_source b.normal one handled read mq (same ▸ at_)
    exact ⟨list, span, _, entry, written⟩
  · intro q mq
    obtain ⟨q₀, mq₀, e⟩ := Handle.mapM_some p.pending q mq
    obtain ⟨k, at_, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨list, span, entry, written⟩ := request_source b.normal one handled read (sub.subset mq₀) at_
    exact ⟨list, span, entry, written⟩

/-- **A safe claim leaves open exactly the requests that are not selected.** -/
theorem open_safe {g m route idle bindings scope ks ps rs pending}
    (h : Claim g m route idle bindings scope ks ps rs pending .safe) (k : Occurrence) :
    (∃ q ∈ pending, q.at_ = k) ↔ ∃ s, (k, s) ∈ rs ∧ s ≠ .selected := by
  obtain ⟨n, c, _, b, _, _, _, _, _, rs₀, pending₀, out₀, ⟨_, _, d, _⟩, p⟩ := h
  have safe : out₀ = .safe := by
    have e := p.outcome
    cases out₀ with
    | refinementViolation tr f =>
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
      cases e
    | _ => exact Option.some.inj e
  subst safe
  constructor
  · rintro ⟨q, mq, rfl⟩
    obtain ⟨q₀, mq₀, e⟩ := Handle.mapM_some p.pending q mq
    obtain ⟨k, at_, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨s, ms, no⟩ := (RefineStatementV11.open_safe d q₀.at_).mp ⟨q₀, mq₀, rfl⟩
    obtain ⟨r, mr, e⟩ := mapM_each p.requests _ ms
    simp only [standingAt, at_, Option.map_some, Option.some.injEq] at e
    exact ⟨s, e ▸ mr, no⟩
  · rintro ⟨s, ms, no⟩
    obtain ⟨⟨k₀, s₀⟩, ms₀, e⟩ := Handle.mapM_some p.requests _ ms
    obtain ⟨_, at_, e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨q₀, mq₀, same⟩ := (RefineStatementV11.open_safe d k₀).mpr ⟨s₀, ms₀, no⟩
    obtain ⟨q, mq, e⟩ := mapM_each p.pending q₀ mq₀
    simp only [requestAt, same, at_, Option.map_some, Option.some.injEq] at e
    exact ⟨q, mq, by rw [← e]⟩

/-! ## What the claims say of each other -/

theorem failure_inj {g m n} (h : compose g m = .ok n) {a b f} (ha : n.failure a = some f)
    (hb : n.failure b = some f) : a = b := by
  cases a <;> cases b <;> simp only [Normal.failure, Option.map_eq_some_iff] at ha hb <;>
    obtain ⟨k, pa, rfl⟩ := ha <;> obtain ⟨k', pb, e⟩ := hb <;> cases e
  · rw [request_inj h pa pb]
  · rw [request_inj h pa pb]

theorem outcome_inj {g m n} (h : compose g m = .ok n) {a b o} (ha : outcomeAt n a = some o)
    (hb : outcomeAt n b = some o) : a = b := by
  have failed : ∀ {a tr f}, outcomeAt n a = some (.refinementViolation tr f) →
      ∃ k, a = .refinementViolation tr k ∧ n.failure k = some f := by
    intro a tr f e
    cases a with
    | refinementViolation tr' k =>
      obtain ⟨_, at_, e⟩ := Option.map_eq_some_iff.mp e
      cases e
      exact ⟨k, rfl, at_⟩
    | _ => cases e
  have other : ∀ {a o}, outcomeAt n a = some o → (∀ tr f, o ≠ .refinementViolation tr f) → a = o := by
    intro a o e no
    cases a with
    | refinementViolation tr' k =>
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp e
      exact absurd e.symm (no _ _)
    | _ => exact Option.some.inj e
  cases o with
  | refinementViolation tr f =>
    obtain ⟨k, rfl, pa⟩ := failed ha
    obtain ⟨k', rfl, pb⟩ := failed hb
    rw [failure_inj h pa pb]
  | _ => rw [other ha nofun, other hb nofun]

/-- Everything that a claim lists is a function of the source, the route and the outcome. -/
theorem claim_fixed {g m route idle idle' bindings bindings' scope scope' ks ks' ps ps' rs rs' pending pending' out}
    (a : Claim g m route idle bindings scope ks ps rs pending out)
    (b : Claim g m route idle' bindings' scope' ks' ps' rs' pending' out) :
    idle = idle' ∧ bindings = bindings' ∧ scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' := by
  obtain ⟨n, _, _, bound, rfl, rfl, _, _, _, _, _, _, claim, p⟩ := a
  obtain ⟨n', _, _, bound', rfl, rfl, _, _, _, _, _, _, claim', p'⟩ := b
  obtain ⟨rfl, rfl, _⟩ := bound.unique bound'
  cases outcome_inj bound.normal p.outcome p'.outcome
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := RefineStatementV11.claim_fixed claim claim'
  exact ⟨rfl, rfl, Option.some.inj (p.scope.symm.trans p'.scope),
    Option.some.inj (p.constraints.symm.trans p'.constraints),
    Option.some.inj (p.properties.symm.trans p'.properties), Option.some.inj (p.requests.symm.trans p'.requests),
    Option.some.inj (p.pending.symm.trans p'.pending)⟩

/-- A model that is safe by a route has no failure by that route, under any description. -/
theorem claim_exclusive {g m route idle idle' bindings bindings' scope scope' ks ks' ps ps' rs rs' pending pending'
    out} (a : Claim g m route idle bindings scope ks ps rs pending .safe)
    (b : Claim g m route idle' bindings' scope' ks' ps' rs' pending' out) : out = .safe := by
  obtain ⟨n, _, _, bound, _, _, _, _, _, _, _, out₀, claim, p⟩ := a
  obtain ⟨n', _, _, bound', _, _, _, _, _, _, _, out₁, claim', p'⟩ := b
  obtain ⟨rfl, rfl, _⟩ := bound.unique bound'
  have safe : outcomeAt n .safe = some .safe := rfl
  cases outcome_inj bound.normal p.outcome safe
  cases RefineStatementV11.claim_exclusive claim claim'
  exact (Option.some.inj p'.outcome).symm

/-- A safe claim gives the verdict of `V11Compose`, in the scope that this has. -/
theorem claim_safe {g m route idle bindings scope ks ps rs pending}
    (h : Claim g m route idle bindings scope ks ps rs pending .safe) : ∃ coverage, SafeQ g m route coverage := by
  obtain ⟨n, c, coverage, bound, _, _, _, _, _, _, _, out₀, claim, p⟩ := h
  have safe : outcomeAt n .safe = some .safe := rfl
  cases outcome_inj bound.normal p.outcome safe
  obtain ⟨_, _, _, c', b, s⟩ := claim
  cases Except.ok.inj (b.1.symm.trans bound.read)
  exact ⟨coverage, n, c, bound, s⟩

/-- **Full.** A safe claim that omits nothing leaves no request open, and each one holds. -/
theorem full_safe {g m route idle bindings ks ps rs pending}
    (h : Claim g m route idle bindings .Full ks ps rs pending .safe) : pending = [] ∧ ∀ r ∈ rs, r.2 = .selected := by
  have all := open_safe h
  obtain ⟨n, c, _, bound, _, _, scope₀, _, _, _, pending₀, out₀, claim, p⟩ := h
  have safe : outcomeAt n .safe = some .safe := rfl
  cases outcome_inj bound.normal p.outcome safe
  have full : scope₀ = .Full := by
    have e := p.scope
    cases scope₀ with
    | Full => rfl
    | Projected x xs =>
      simp only [scopeAt, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at e
      obtain ⟨_, _, _, _, e⟩ := e
      cases e
  subst full
  obtain ⟨_, _, _, none, _⟩ := RefineStatementV11.recover_full claim
  subst none
  have empty : pending = [] := (Option.some.inj p.pending).symm
  refine ⟨empty, fun ⟨k, s⟩ mr => Decidable.byContradiction fun no => ?_⟩
  obtain ⟨q, mq, _⟩ := (all k).mpr ⟨s, mr, no⟩
  rw [empty] at mq
  cases mq

/-- Without handlers every place is that of the source already. -/
theorem placed_plain {n : Normal} (none : n.handled = none) {scope scope' ks ks' ps ps' rs rs' out out'}
    {pending pending' : List Request} (own : ∀ q ∈ pending, q.pending.position = q.at_.position) :
    Placed n scope scope' ks ks' ps ps' rs rs' pending pending' out out' ↔
      scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' ∧ out = out' := by
  have omission : ∀ s, omissionAt n s = some s := fun ⟨k, i⟩ => by
    unfold omissionAt
    split
    · rename_i same
      cases eq_of_beq same
      simp only [Normal.position, none, Option.map_some]
    · simp only [Normal.setting, none]
  have a : scopeAt n scope = some scope := by
    cases scope with
    | Full => rfl
    | Projected x xs => simp [scopeAt, omission, mapM_same fun x _ => omission x]
  have b : ks.mapM n.setting = some ks := mapM_same fun _ _ => by simp [Normal.setting, none]
  have c : listingAt n ps = some ps := by cases ps <;> simp [listingAt, Normal.setting, none]
  have d : rs.mapM (standingAt n) = some rs := mapM_same fun _ _ => by simp [standingAt, Normal.request, none]
  have e : pending.mapM (requestAt n) = some pending := mapM_same fun q mq => by
    simp only [requestAt, Normal.request, none, Option.map_some, ← own q mq]
  have f : outcomeAt n out = some out := by
    cases out with
    | refinementViolation tr f => cases f <;> simp [outcomeAt, Normal.failure, Normal.request, none]
    | _ => rfl
  constructor
  · intro p
    exact ⟨Option.some.inj (a.symm.trans p.scope), Option.some.inj (b.symm.trans p.constraints),
      Option.some.inj (c.symm.trans p.properties), Option.some.inj (d.symm.trans p.requests),
      Option.some.inj (e.symm.trans p.pending), Option.some.inj (f.symm.trans p.outcome)⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨a, b, c, d, e, f⟩

/-- **Preservation.** Where no pass has anything to do, a claim here is one of `RefineStatementV11`, word for word,
and lists no binding and no idle function. The model has to be one that `readR` reads. A claim there that a state
fails does not say so. -/
theorem claim_plain {g m route idle bindings scope ks ps rs pending out}
    (first : g.files.all F0.V11.Specialize.plainFile = true) (free : handlerFree g = true) :
    Claim g m route idle bindings scope ks ps rs pending out ↔ idle = [] ∧ bindings = [] ∧
      (readR g m route).toOption.isSome = true ∧ RefineStatementV11.Claim g m route scope ks ps rs pending out := by
  have normal : compose g m = .ok ⟨⟨g.entry, [], 0, [], [], g⟩, none⟩ :=
    compose_iff.mpr ⟨F0.V11.Specialize.specializes_iff.mpr (.inl ⟨first, rfl⟩), free⟩
  have own : ∀ {scope ks ps rs pending out}, RefineStatementV11.Claim g m route scope ks ps rs pending out →
      ∀ q ∈ pending, q.pending.position = q.at_.position := by
    rintro _ _ _ _ _ _ ⟨_, _, d, _⟩ q mq
    obtain ⟨qs, read, _, _, sub⟩ := RefineStatementV11.claim_requests d
    exact requests_position read q (sub.subset mq)
  constructor
  · rintro ⟨n, c, _, b, rfl, rfl, _, _, _, _, _, _, claim, p⟩
    cases Except.ok.inj (normal.symm.trans b.normal)
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := (placed_plain rfl (own claim)).mp p
    have read : readR g m route = .ok c := b.read
    exact ⟨rfl, rfl, by rw [read]; rfl, claim⟩
  · rintro ⟨rfl, rfl, some_, claim⟩
    cases read : readR g m route with
    | error => rw [read] at some_; cases some_
    | ok c =>
      exact ⟨_, c, _, bound_plain normal rfl read, rfl, rfl, _, _, _, _, _, _, claim,
        (placed_plain rfl (own claim)).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ## Claims from proofs -/

/-- A failure of the source in the words of the statement, at its place in the normal form. -/
theorem verdict_safe {g m route coverage n c} (b : BoundQ g m route coverage n c) (s : c.Safe) :
    RefineStatementV11.Verdict n.graph m route c.steps.context.base.scope .safe := ⟨c, b.boundR, s⟩

theorem verdict_state {g m route coverage n c tr f} (b : BoundQ g m route coverage n c)
    (v : n.fails c tr (.state f)) :
    RefineStatementV11.Verdict n.graph m route c.steps.context.base.scope (.violation tr f) :=
  ⟨_, boundC_of_boundS (boundS_of_boundR b.boundR), v⟩

theorem verdict_step {g m route coverage n c tr f} (b : BoundQ g m route coverage n c)
    (v : n.fails c tr (.step f)) :
    RefineStatementV11.Verdict n.graph m route c.steps.context.base.scope (.stepViolation tr f) :=
  ⟨_, boundS_of_boundR b.boundR, v⟩

theorem verdict_refinement {g m route coverage n c tr k} (b : BoundQ g m route coverage n c)
    (v : c.Violation tr k) :
    RefineStatementV11.Verdict n.graph m route c.steps.context.base.scope (.refinementViolation tr k) :=
  ⟨c, b.boundR, v⟩

/-- The requests that a claim leaves open, at their places in the source. -/
def pendingOf (n : Normal) (m : String) (route : Route) (out : Outcome) : List Request :=
  ((RefineStatementV11.pendingOf n.graph m route out).mapM (requestAt n)).getD []

/-- A claim about the normal form is one about the source, once every place in it is found there. The kernel
evaluates the equations. -/
theorem claim {g m route coverage n c scope scope' ks ks' ps ps' rs rs' out out'}
    (bound : BoundQ g m route coverage n c)
    (inner : RefineStatementV11.Claim n.graph m route scope ks ps rs (RefineStatementV11.pendingOf n.graph m route out) out)
    (scopes : scopeAt n scope = some scope') (constraints : ks.mapM n.setting = some ks')
    (properties : listingAt n ps = some ps') (requests : rs.mapM (standingAt n) = some rs')
    (pending : ((RefineStatementV11.pendingOf n.graph m route out).mapM (requestAt n)).isSome = true)
    (outcome : outcomeAt n out = some out') :
    Claim g m route n.generic.idle n.bindings scope' ks' ps' rs' (pendingOf n m route out) out' := by
  obtain ⟨qs, e⟩ := Option.isSome_iff_exists.mp pending
  exact ⟨n, c, coverage, bound, rfl, rfl, scope, ks, ps, rs, _, out, inner, scopes, constraints, properties,
    requests, by simp only [pendingOf, e, Option.getD_some], outcome⟩

/-! ## Sources with imports -/

/-- The claim about a source that `Import.flatten` may have made one file of. `items` and `origins` are the places
in the source of the declarations and of the entries of the model there, in order, and `copies` the handlers that
serve two effects. Every place in the rest of the claim is one of the flat model, so `origins` has its source. -/
def ImportClaim (g : Graph) (m : String) (route : Route) (items : List Import.Place) (origins : List Import.Origin)
    (copies : List Import.Copy) (idle : List String) (bindings : List Binding) (scope : Scope)
    (constraints : List Setting) (properties : Option Listing) (requests : List (Occurrence × Standing))
    (pending : List Request) (out : Outcome) : Prop :=
  ∃ n, Import.flatten g m = .ok n ∧ items = n.items ∧ origins = n.origins ∧ copies = n.copies ∧
    Claim n.graph m route idle bindings scope constraints properties requests pending out

theorem import_flat {g m n route idle bindings scope ks ps rs pending out} (h : Import.flatten g m = .ok n)
    (claim : Claim n.graph m route idle bindings scope ks ps rs pending out) :
    ImportClaim g m route n.items n.origins n.copies idle bindings scope ks ps rs pending out :=
  ⟨n, h, rfl, rfl, rfl, claim⟩

/-- **Preservation.** Where there is nothing to flatten, the claim is `Claim`, word for word. -/
theorem import_plain {g m route items origins copies idle bindings scope ks ps rs pending out}
    (free : Import.needed g = false) :
    ImportClaim g m route items origins copies idle bindings scope ks ps rs pending out ↔
      items = [] ∧ origins = [] ∧ copies = [] ∧ Claim g m route idle bindings scope ks ps rs pending out := by
  constructor
  · rintro ⟨n, e, rfl, rfl, rfl, claim⟩
    cases Except.ok.inj ((Import.flatten_plain free).symm.trans e)
    exact ⟨rfl, rfl, rfl, claim⟩
  · rintro ⟨rfl, rfl, rfl, claim⟩
    exact ⟨_, Import.flatten_plain free, rfl, rfl, rfl, claim⟩

/-- Everything that a claim lists is a function of the source, the route and the outcome. -/
theorem import_fixed {g m route items items' origins origins' copies copies' idle idle' bindings bindings' scope scope'
    ks ks' ps ps' rs rs' pending pending' out}
    (a : ImportClaim g m route items origins copies idle bindings scope ks ps rs pending out)
    (b : ImportClaim g m route items' origins' copies' idle' bindings' scope' ks' ps' rs' pending' out) :
    (items = items' ∧ origins = origins' ∧ copies = copies') ∧ idle = idle' ∧ bindings = bindings' ∧
      scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' := by
  obtain ⟨n, e, rfl, rfl, rfl, claim⟩ := a
  obtain ⟨n', e', rfl, rfl, rfl, claim'⟩ := b
  cases Except.ok.inj (e.symm.trans e')
  exact ⟨⟨rfl, rfl, rfl⟩, claim_fixed claim claim'⟩

/-- A model that is safe by a route has no failure by that route. -/
theorem import_exclusive {g m route items items' origins origins' copies copies' idle idle' bindings bindings' scope
    scope' ks ks' ps ps' rs rs' pending pending' out}
    (a : ImportClaim g m route items origins copies idle bindings scope ks ps rs pending .safe)
    (b : ImportClaim g m route items' origins' copies' idle' bindings' scope' ks' ps' rs' pending' out) :
    out = .safe := by
  obtain ⟨n, e, _, _, _, claim⟩ := a
  obtain ⟨n', e', _, _, _, claim'⟩ := b
  cases Except.ok.inj (e.symm.trans e')
  exact claim_exclusive claim claim'

theorem import_safe {g m route items origins copies idle bindings scope ks ps rs pending}
    (h : ImportClaim g m route items origins copies idle bindings scope ks ps rs pending .safe) :
    ∃ coverage, Import.SafeI g m route coverage := by
  obtain ⟨n, e, _, _, _, claim⟩ := h
  obtain ⟨coverage, safe⟩ := claim_safe claim
  exact ⟨coverage, n, e, safe⟩

/-- **Every declaration is accounted for.** Each one of every file is in the flat file, but for imports and the
models of imported files, and each one there is a declaration of the source with its span. -/
theorem import_items {g m route items origins copies idle bindings scope ks ps rs pending out}
    (h : ImportClaim g m route items origins copies idle bindings scope ks ps rs pending out)
    (busy : Import.needed g = true) :
    (∀ s ∈ g.files, ∀ {k : Nat} {i}, s.ast.items[k]? = some i → Import.leaves g s i = false → ⟨s.path, k⟩ ∈ items) ∧
      ∃ n f x, Import.flatten g m = .ok n ∧ items = n.items ∧ origins = n.origins ∧ Import.Placed g m n f x := by
  obtain ⟨n, e, rfl, rfl, rfl, _⟩ := h
  obtain ⟨f, x, p⟩ := Import.flat_placed (Import.flatten_needed busy e)
  exact ⟨p.whole, n, f, x, e, rfl, rfl, p⟩

/-- **Every setting that a claim names is one of the source**: a constraint, the step properties or a request stands
at an origin, and it has the span that is written there. -/
theorem import_places {g m route items origins copies idle bindings scope ks ps rs pending out}
    (h : ImportClaim g m route items origins copies idle bindings scope ks ps rs pending out)
    (busy : Import.needed g = true) (bound : bindings ≠ []) :
    (∀ s ∈ ks, ∃ o key v span, origins[s.2]? = some o ∧ o.span g = some span ∧
        Import.entrySpan (.set key v span) = span ∧ key.text = s.1) ∧
      (∀ l, ps = some l → ∃ o span, origins[l.position]? = some o ∧ o.span g = some span) ∧
      (∀ r ∈ rs, ∃ o span, origins[r.1.position]? = some o ∧ o.span g = some span) ∧
      ∀ q ∈ pending, ∃ o span, origins[q.at_.position]? = some o ∧ o.span g = some span := by
  obtain ⟨n, e, rfl, rfl, rfl, claim⟩ := h
  obtain ⟨f, x, p⟩ := Import.flat_placed (Import.flatten_needed busy e)
  have one : Selected n.graph m f x := ⟨p.file, p.model⟩
  refine ⟨fun s ms => ?_, fun l is => ?_, fun r mr => ?_, fun q mq => ?_⟩
  · obtain ⟨key, v, span, at_, name⟩ := claim_constraints claim one bound s ms
    obtain ⟨o, there, same⟩ := p.entry at_
    exact ⟨o, key, v, span, there, same, rfl, name⟩
  · subst is
    obtain ⟨key, v, span, at_, _⟩ := claim_properties claim one bound
    obtain ⟨o, there, same⟩ := p.entry at_
    exact ⟨o, _, there, same⟩
  · obtain ⟨list, span, w, at_, _⟩ := (claim_requests claim one bound).1 r mr
    obtain ⟨o, there, same⟩ := p.entry at_
    exact ⟨o, _, there, same⟩
  · obtain ⟨list, span, at_, _⟩ := (claim_requests claim one bound).2 q mq
    obtain ⟨o, there, same⟩ := p.entry at_
    exact ⟨o, _, there, same⟩

end ComposeStatementV11
