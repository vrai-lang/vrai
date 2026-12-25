import ComposeStatementV11
import BehaviorStatementV11

/-!
# One fairness for properties and requests, at the places of the source

Unsigned and experimental. `BehaviorStatementV11.Claim` is about a graph that the readers take as it is. The claim here
is about a source with imports, handlers or generic functions: the normal form of its one flat file has a new outcome of
that statement, and everything that the claim names is at its place in the flat model. `origins` has the source of each
place, as in `ComposeStatementV11.ImportClaim`. An older outcome has the claims of `ComposeStatementV11` and none here.

The clauses that a request asks for (`Owed.selected`) are those of its spec, at their places there. Every other place is
one of the model.
-/

namespace PlacedBehaviorStatementV11
open Surface F0.V11
open F0.V11.Compose
open F0.V11.Handle (Binding)
open SourceDraft (Setting Scope)
open ComposeStatementV11 (scopeAt listingAt standingAt requestAt)
open BehaviorStatementV11 (Outcome Lists)

/-- An entry of the list of a setting, at its place in the source. The setting has to have that name. -/
def entryAt (n : Normal) (key : String) (k : Occurrence) : Option Occurrence :=
  (n.setting (key, k.position)).map fun s => ⟨s.2, k.index⟩

def instanceAt (n : Normal) (i : Instance) : Option Instance :=
  (entryAt n "fairness" i.at_).map fun k => { i with at_ := k }

def listsAt (n : Normal) (r : Lists) : Option Lists := do
  return ⟨← r.asked.mapM fun a => (entryAt n "properties" a.1).map (·, a.2),
    ← r.owed.mapM fun a => (n.request a.1).map (·, a.2), ← r.model.mapM (instanceAt n),
    ← r.vacant.mapM (entryAt n "fairness"), ← r.views.mapM (entryAt n "fairness")⟩

def outcomeAt (n : Normal) : Outcome → Option Outcome
  | .older _ => none
  | .holds ps ks => do return .holds (← ps.mapM (entryAt n "properties")) (← ks.mapM n.request)
  | .refuted k l => (entryAt n "properties" k).map (.refuted · l)
  | .broken k i l => (n.request k).map (.broken · i l)
  | .violation tr f => (n.failure f).map (.violation tr)

/-- What a claim about the normal form names, and the same in the places of the source. -/
structure Placed (n : Normal) (scope scope' : Scope) (ks ks' : List Setting) (ps ps' : Option Listing)
    (rs rs' : List (Occurrence × Standing)) (lists lists' : Lists) (pending pending' : List Request)
    (out out' : Outcome) : Prop where
  scope : scopeAt n scope = some scope'
  constraints : ks.mapM n.setting = some ks'
  properties : listingAt n ps = some ps'
  requests : rs.mapM (standingAt n) = some rs'
  lists : listsAt n lists = some lists'
  pending : pending.mapM (requestAt n) = some pending'
  outcome : outcomeAt n out = some out'

def Claim (g : Graph) (m : String) (items : List Import.Place) (origins : List Import.Origin)
    (copies : List Import.Copy) (idle : List String) (bindings : List Binding) (scope : Scope)
    (constraints : List Setting) (steps : Option Listing) (requests : List (Occurrence × Standing)) (lists : Lists)
    (pending : List Request) (out : Outcome) : Prop :=
  ∃ f n c coverage, Import.flatten g m = .ok f ∧ items = f.items ∧ origins = f.origins ∧ copies = f.copies ∧
    BoundQ f.graph m .finite coverage n c ∧ idle = n.generic.idle ∧ bindings = n.bindings ∧
    ∃ scope₀ ks₀ ps₀ rs₀ lists₀ pending₀ out₀,
      BehaviorStatementV11.Claim n.graph m scope₀ ks₀ ps₀ rs₀ lists₀ pending₀ out₀ ∧
        Placed n scope₀ scope ks₀ constraints ps₀ steps rs₀ requests lists₀ lists pending₀ pending out₀ out

/-! ## What the claims say -/

/-- What was used up is a function of the source, whatever the outcome. -/
theorem claim_passes {g m items items' origins origins' copies copies' idle idle' bindings bindings' scope scope' ks ks'
    ps ps' rs rs' r r' pending pending' out out'}
    (a : Claim g m items origins copies idle bindings scope ks ps rs r pending out)
    (b : Claim g m items' origins' copies' idle' bindings' scope' ks' ps' rs' r' pending' out') :
    items = items' ∧ origins = origins' ∧ copies = copies' ∧ idle = idle' ∧ bindings = bindings' := by
  obtain ⟨f, n, _, _, e, rfl, rfl, rfl, bound, rfl, rfl, _⟩ := a
  obtain ⟨f', n', _, _, e', rfl, rfl, rfl, bound', rfl, rfl, _⟩ := b
  cases Except.ok.inj (e.symm.trans e')
  obtain ⟨rfl, rfl, _⟩ := bound.unique bound'
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **That something holds includes that the model is safe**, by the verdict of `V11LinkImports`. -/
theorem claim_safe {g m items origins copies idle bindings scope ks ps rs r pending hs is}
    (h : Claim g m items origins copies idle bindings scope ks ps rs r pending (.holds hs is)) :
    ∃ coverage, Import.SafeI g m .finite coverage := by
  obtain ⟨f, n, c, coverage, e, _, _, _, bound, _, _, _, _, _, _, _, _, out, ⟨_, _, _, v⟩, p⟩ := h
  have holds : ∃ hs' is', out = .holds hs' is' := by
    have o := p.outcome
    cases out with
    | holds hs' is' => exact ⟨hs', is', rfl⟩
    | older => cases o
    | refuted k => simp [outcomeAt] at o
    | broken k => simp [outcomeAt] at o
    | violation => simp [outcomeAt] at o
  obtain ⟨_, _, rfl⟩ := holds
  obtain ⟨d, b, safe⟩ := safeR_of_safeB v
  cases Except.ok.inj (b.1.symm.trans bound.boundR.1)
  exact ⟨coverage, f, e, n, _, bound, safe⟩

/-- A claim that omits nothing is one about a claim that omits nothing. So `full_holds` is about it. -/
theorem claim_full {g m items origins copies idle bindings ks ps rs r pending out}
    (h : Claim g m items origins copies idle bindings .Full ks ps rs r pending out) :
    ∃ f n ks₀ ps₀ rs₀ r₀ pending₀ out₀, Import.flatten g m = .ok f ∧ compose f.graph m = .ok n ∧
      BehaviorStatementV11.Claim n.graph m .Full ks₀ ps₀ rs₀ r₀ pending₀ out₀ ∧ outcomeAt n out₀ = some out := by
  obtain ⟨f, n, c, coverage, e, _, _, _, bound, _, _, scope, _, _, _, _, _, _, claim, p⟩ := h
  have full : scope = .Full := by
    have s := p.scope
    cases scope with
    | Full => rfl
    | Projected x xs =>
      simp only [scopeAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at s
      obtain ⟨_, _, _, _, no⟩ := s
      cases no
  subst full
  exact ⟨f, n, _, _, _, _, _, _, e, bound.normal, claim, p.outcome⟩

/-! ## Claims from proofs -/

/-- The requests that a claim leaves open, at their places in the source. -/
def pendingOf (n : Normal) (m : String) (out : Outcome) : List Request :=
  ((BehaviorStatementV11.pendingOf n.graph m out).mapM (requestAt n)).getD []

/-- A claim about the normal form is one about the source, once every place in it is found there. The kernel
evaluates the equations. -/
theorem claim {g m f coverage n c scope scope' ks ks' ps ps' rs rs' r r' out out'} (flat : Import.flatten g m = .ok f)
    (bound : BoundQ f.graph m .finite coverage n c)
    (inner : BehaviorStatementV11.Claim n.graph m scope ks ps rs r (BehaviorStatementV11.pendingOf n.graph m out) out)
    (scopes : scopeAt n scope = some scope') (constraints : ks.mapM n.setting = some ks')
    (properties : listingAt n ps = some ps') (requests : rs.mapM (standingAt n) = some rs')
    (lists : listsAt n r = some r')
    (pending : ((BehaviorStatementV11.pendingOf n.graph m out).mapM (requestAt n)).isSome = true)
    (outcome : outcomeAt n out = some out') :
    Claim g m f.items f.origins f.copies n.generic.idle n.bindings scope' ks' ps' rs' r' (pendingOf n m out) out' := by
  obtain ⟨qs, e⟩ := Option.isSome_iff_exists.mp pending
  exact ⟨f, n, c, coverage, flat, rfl, rfl, rfl, bound, rfl, rfl, scope, ks, ps, rs, r, _, out, inner, scopes,
    constraints, properties, requests, lists, by simp only [pendingOf, e, Option.getD_some], outcome⟩

end PlacedBehaviorStatementV11
