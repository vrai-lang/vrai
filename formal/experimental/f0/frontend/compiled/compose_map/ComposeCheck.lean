import ComposeStatementV11
import V11ComposeCert

/-! Finite composition replay on a decoded source graph. The only speculative
inputs are a finite certificate and redundant source locations. -/
namespace F0.V11.Compiled.ComposeMap

open Surface (Graph)
open SourceDraft (Scope Setting)
open Compose (Normal BoundQ compose)
open ComposeStatementV11
open RefineStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

inductive ProofData where
  | tree (states : Tree)
  | state (reversed : List V) (slot : Nat)

structure Locations where
  items : List Import.Place
  origins : List Import.Origin
  copies : List Import.Copy
  deriving DecidableEq

structure Evidence where
  proof : ProofData
  bindings : List Handle.Binding
  locations : Option Locations

inductive Reason where
  | fault | gap | limit | flatten | locations | normalization | bindings | program | coverage
  | places | commitment | unsupported | noStart | closure | earlier | predicate
  | description | scope | settings | listing | standings | pending | outcome
  deriving DecidableEq, Repr

structure Report where
  idle : List String
  bindings : List Handle.Binding
  scope : Scope
  settings : List Setting
  listing : Option Listing
  standings : List (Occurrence × Standing)
  pending : List Request
  out : Outcome

inductive Decision where
  | direct (r : Report)
  | imported (places : Locations) (r : Report)

def failureReason (p : Program) : List V → Reason
  | [] => .predicate
  | v :: _ =>
    match p.diagnostic v with
    | .gap _ => .gap
    | .fault | .ok (some .stepFault) | .ok (some (.predicateFault _)) => .fault
    | _ => .predicate

def replay (c : RefineContext) : ProofData → Except Reason Outcome
  | .tree t =>
    if Compose.closes c t = true then .ok .safe else .error .closure
  | .state tr i =>
    if c.steps.quietly tr.tail && c.quietly tr.tail then
      if brokenC c.steps.context tr (.predicateFalse i) = true then
        .ok (.violation tr (.predicateFalse i))
      else .error (failureReason c.steps.context.base tr)
    else .error .earlier

/-- No projection on success. A state failure can leave refinement requests
open. Only the setting of each such request may then be omitted. -/
def innerScope (c : RefineContext) : Outcome → Scope
  | .violation _ _ =>
    StepStatementV11.scopeOf ((c.standings.map fun r => ("refines", r.1.position)).eraseDups)
  | _ => .Full

/-- Check all six reverse maps, including the empty-list cases. -/
def locate (n : Normal) (m : String) (sc : Scope) (ks : List Setting) (ps : Option Listing)
    (rs : List (Occurrence × Standing)) (out : Outcome) : Except Reason Report :=
  match scopeAt n sc with
  | none => .error .scope
  | some scope =>
    match ks.mapM n.setting with
    | none => .error .settings
    | some settings =>
      match listingAt n ps with
      | none => .error .listing
      | some listing =>
        match rs.mapM (standingAt n) with
        | none => .error .standings
        | some standings =>
          match (RefineStatementV11.pendingOf n.graph m .finite out).mapM (requestAt n) with
          | none => .error .pending
          | some pending =>
            match outcomeAt n out with
            | none => .error .outcome
            | some result => .ok ⟨n.generic.idle, n.bindings, scope, settings, listing, standings, pending, result⟩

def describe (n : Normal) (m : String) (c : RefineContext) (out : Outcome) : Except Reason Report :=
  let ks := c.steps.context.constraints.map (·.source.setting)
  let sc := innerScope c out
  if RefineStatementV11.describes n.graph m .finite sc ks c.steps.setting c.standings
      c.steps.context.base.scope out = true then
    locate n m sc ks c.steps.setting c.standings out
  else .error .description

def checkNormal (n : Normal) (m : String) (e : Evidence) : Except Reason Report :=
  if e.bindings = n.bindings then
    match readR n.graph m .finite with
    | .error _ => .error .program
    | .ok c =>
      match n.scope c.steps.context.base.scope with
      | none => .error .coverage
      | some _ =>
        if n.places c = true then
          if n.commits m c.steps.context = true then
            if c.standings.all (fun r => decide (r.2 = .selected)) = true then
              if c.steps.context.base.starts.isEmpty then .error .noStart else
              match replay c e.proof with
              | .error why => .error why
              | .ok out => describe n m c out
            else .error .unsupported
          else .error .commitment
        else .error .places
  else .error .bindings

def size : ProofData → Nat
  | .tree t => t.count
  | .state tr _ => tr.length

/-- Try the source itself first. Only an unavailable normal form can
require the linker. No retry after a failed evidence check. The exclusive
limit counts all supplied tree nodes or trace states, including repeats. -/
def checkCompose (g : Graph) (m : String) (limit : Nat) (e : Evidence) : Except Reason Decision :=
  if size e.proof < limit then
    match compose g m with
    | .ok n =>
      if e.locations = none then
        match checkNormal n m e with
        | .error why => .error why
        | .ok r => .ok (.direct r)
      else .error .locations
    | .error _ =>
      if Import.needed g then
        match Import.flatten g m with
        | .error _ => .error .flatten
        | .ok flat =>
          let loc := Locations.mk flat.items flat.origins flat.copies
          if e.locations = some loc then
            match compose flat.graph m with
            | .error _ => .error .normalization
            | .ok n =>
              match checkNormal n m e with
              | .error why => .error why
              | .ok r => .ok (.imported loc r)
          else .error .locations
      else .error .normalization
  else .error .limit

theorem replay_sound {g m cov n c p out} (b : BoundQ g m .finite cov n c)
    (ok : replay c p = .ok out) :
    RefineStatementV11.Verdict n.graph m .finite c.steps.context.base.scope out := by
  cases p with
  | tree t =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    rename_i closed
    cases ok
    exact verdict_safe b (Compose.closes_sound closed)
  | state tr i =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i failed
    cases ok
    exact verdict_state b ((Compose.violationQ_normal (tr := tr) (f := .state (.predicateFalse i)) b).mp (Compose.stateQ b failed))

theorem locate_sound {g m cov n c sc ks ps rs out r} (b : BoundQ g m .finite cov n c)
    (inner : RefineStatementV11.Claim n.graph m .finite sc ks ps rs
      (RefineStatementV11.pendingOf n.graph m .finite out) out)
    (ok : locate n m sc ks ps rs out = .ok r) :
    r.bindings = n.bindings ∧
    Claim g m .finite r.idle r.bindings r.scope r.settings r.listing r.standings r.pending r.out := by
  unfold locate at ok
  split at ok <;> try contradiction
  rename_i sc' hs
  split at ok <;> try contradiction
  rename_i ks' hk
  split at ok <;> try contradiction
  rename_i ps' hp
  split at ok <;> try contradiction
  rename_i rs' hr
  split at ok <;> try contradiction
  rename_i pending hq
  split at ok <;> try contradiction
  rename_i out' ho
  cases ok
  have lifted := ComposeStatementV11.claim b inner hs hk hp hr (by rw [hq]; rfl) ho
  simp only [ComposeStatementV11.pendingOf, hq, Option.getD_some] at lifted
  exact ⟨rfl, lifted⟩

theorem checkNormal_sound {g m n e r} (src : compose g m = .ok n)
    (ok : checkNormal n m e = .ok r) :
    e.bindings = r.bindings ∧
    Claim g m .finite r.idle r.bindings r.scope r.settings r.listing r.standings r.pending r.out := by
  unfold checkNormal at ok
  split at ok <;> try contradiction
  rename_i bindings
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  rename_i cov scope
  split at ok <;> try contradiction
  rename_i places
  split at ok <;> try contradiction
  rename_i commits
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i out replayed
  have b : BoundQ g m .finite cov n c := ⟨src, read, scope, places, commits⟩
  simp only [describe] at ok
  split at ok <;> try contradiction
  rename_i desc
  have inner := RefineStatementV11.claim desc (replay_sound b replayed)
  obtain ⟨eq, h⟩ := locate_sound b inner ok
  exact ⟨bindings.trans eq.symm, h⟩

/-- The precise source statement depends on the result tag. Flattening
never promotes a claim about the linked graph into a direct one. -/
theorem checkCompose_sound {g m limit e d} (ok : checkCompose g m limit e = .ok d) :
    size e.proof < limit ∧
    match d with
    | .direct r =>
      e.locations = none ∧ e.bindings = r.bindings ∧
      Claim g m .finite r.idle r.bindings r.scope r.settings r.listing r.standings r.pending r.out
    | .imported loc r =>
      e.locations = some loc ∧ e.bindings = r.bindings ∧
      ImportClaim g m .finite loc.items loc.origins loc.copies r.idle r.bindings r.scope r.settings
        r.listing r.standings r.pending r.out := by
  unfold checkCompose at ok
  split at ok <;> try contradiction
  rename_i small
  refine ⟨small, ?_⟩
  split at ok
  · rename_i n src
    split at ok <;> try contradiction
    rename_i plain
    split at ok <;> try contradiction
    rename_i r checked
    cases ok
    exact ⟨plain, checkNormal_sound src checked⟩
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i flat linked
    try dsimp only at ok
    split at ok <;> try contradiction
    rename_i places
    split at ok <;> try contradiction
    rename_i n src
    split at ok <;> try contradiction
    rename_i r checked
    cases ok
    obtain ⟨eq, h⟩ := checkNormal_sound src checked
    exact ⟨places, eq, import_flat linked h⟩

end F0.V11.Compiled.ComposeMap
