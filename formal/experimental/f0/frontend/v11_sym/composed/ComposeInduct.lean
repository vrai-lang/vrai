import ComposeStatementV11
import SymRefine
import V11LinkImportsQuote

/-! Bind symbolic safety to the existing composition statement. The two readers may
use different tables for step predicates. Only their settings need to be compared
here. Neither the placement checks nor handler commitment depend on the starts. -/

namespace F0.V11.Sym.Composed
open Compose Loads

theorem commits_startAt {n : Normal} {m c raw} :
    n.commits m (startAt c raw) = n.commits m c := by
  unfold Normal.commits
  split
  · unfold Handle.Normal.commits
    split <;> rfl
  · rfl

/-- The normal form in the safety proof is exactly the one computed from the
selected source. Use the actual starts supplied by induction for the binding. -/
theorem bind {g m coverage n scope ks ps rs pending} {c : Context} {raw}
    (normal : compose g m = .ok n)
    (states : BoundC n.graph m c.base.scope (startAt c raw))
    (mapped : n.scope c.base.scope = some coverage)
    (places : n.places ⟨⟨c, c.base, ps, []⟩, rs, []⟩ = true)
    (commits : n.commits m c = true)
    (inner : RefineStatementV11.Claim n.graph m .finite scope ks ps rs pending .safe) :
    ∃ r, BoundQ g m .finite coverage n r := by
  obtain ⟨plan, fs, d, r, read, _⟩ := inner
  obtain ⟨steps, xs, all, standings, _⟩ := readR_parts read.1
  have same := Except.ok.inj ((readS_context steps).symm.trans states.1)
  have listing := Except.ok.inj ((attachedS d.prepared steps).1.symm.trans d.steps)
  obtain ⟨ys, asked, names, _⟩ := d.asked
  cases Except.ok.inj (all.symm.trans asked)
  have requests : r.standings = rs := standings.trans names.symm
  refine ⟨r, normal, read.1, ?_, ?_, ?_⟩
  · rw [same]
    exact mapped
  · unfold Normal.places
    rw [same, listing, requests]
    exact places
  · rw [same, commits_startAt]
    exact commits

open Lean Elab

/-- Data for replay. The checks of AroundC, AroundR and the two claims below
recompute these from the source with an arbitrary run in place of init. -/
structure Subject where
  context : Context
  place : Nat
  filters : List Filter
  steps : Option Listing
  standings : List (Occurrence × Standing)
  omitted : List SourceDraft.Setting
  coverage : F0.Canonical.Coverage
  sourceOmitted : List SourceDraft.Setting
  sourceConstraints : List SourceDraft.Setting
  sourceSteps : Option Listing
  sourceStandings : List (Occurrence × Standing)
  deriving ToExpr

def subjectOf (n : Compose.Normal) (m : String) : Option Subject := do
  let g := n.graph
  let .ok c := Loads.readCR (fun _ _ => .done [.bool false] false) g m | none
  let .ok (plan, fs) := prepare g m | none
  let .ok ps := listing plan m | none
  let some (rs, _) := placings g m .finite | none
  let omitted := RefineStatementV11.retained plan rs []
  let some scope := ComposeStatementV11.scopeAt n (StepStatementV11.scopeOf omitted) | none
  return ⟨{ c with base := { c.base with starts := [] } }, ← Loads.initOf g m, fs, ps, rs, omitted,
          ← n.scope c.base.scope, scope.omitted, ← (SourceStatementV11.slots fs).mapM n.setting,
          ← ComposeStatementV11.listingAt n ps, ← rs.mapM (ComposeStatementV11.standingAt n)⟩

elab "subjectOf% " path:str model:str : term => do
  let n ← Import.flatNormal path.getString model.getString
  let some data := subjectOf n model.getString | throwError "cannot place the normal form"
  return toExpr data

elab "stepTable% " path:str model:str : term => do
  let n ← Import.flatNormal path.getString model.getString
  match judgedOf n.graph model.getString with
  | .ok e => return toExpr e
  | .error why => throwError why

elab "requestOf% " path:str model:str i:num : term => do
  let n ← Import.flatNormal path.getString model.getString
  let .ok (_, rs) := placedOf n.graph model.getString | throwError "cannot read the requests"
  let some r := rs[i.getNat]? | throwError "no such request"
  return toExpr r

end F0.V11.Sym.Composed
