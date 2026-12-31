import Refinement
import CheckConstrained

/-! Plain finite refinement under a nonempty list of state or step constraints.
The cover contains admitted states. All raw starts and all raw steps from the
cover still owe their refinement checks, including the first excluded endpoint. -/
namespace F0.V11.Compiled.RefineConstrained

open Surface (Graph)
open RefineStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

inductive FilteredDecision where
  | refused (why : RefinementError)
  | full_constrained (filters : FilterLabels) (requests : List (Occurrence × Standing))
      (out : Outcome)

/-- The filter determines closure, never which outgoing edges to map.
A witness must pass its filters up to, but need not pass at, the last state. -/
def replayCut (c : RefineContext) : RefinementEvidence → Option RefinementError
  | .holds t =>
    if startsC c.steps.context t = true then
      if t.every (goodC c.steps.context t) = true then
        if opensAll c = true then
          if t.every (goodR c t) = true then none else some .illegalEdge
        else some .unmatchedStart
      else some .closure
    else some .initialCoverage
  | .fails tr f => replayRefinement c (.fails tr f)

theorem replayCut_sound {g m} {c : RefineContext} {e}
    (bound : BoundR g m .finite c.steps.context.base.scope c)
    (plain : c.steps.properties = [])
    (ok : replayCut c e = none) :
    RefineStatementV11.Verdict g m .finite c.steps.context.base.scope (refinementOutcome e) := by
  cases e with
  | holds t =>
    simp only [replayCut] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i body
    split at ok <;> try contradiction
    rename_i opened
    split at ok <;> try contradiction
    exact safeR (all := t) bound
      ⟨c.steps, boundS_of_boundR bound, (StepContext.safe_nil plain).mpr (closedC first body)⟩
      (insideC first body) opened (by assumption)
  | fails tr f =>
    simp only [replayCut, replayRefinement] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact violationR bound (by assumption)

def capLimits (lim : RefinementLimits) : RefinementLimits :=
  ⟨min lim.states 4096, min lim.steps 10000⟩

/-- Names distinguish methods in the same list-valued setting. The labels
are compared to the source, never used to choose predicates or maps. -/
def checkCut (g : Graph) (m : String) (filters : FilterLabels) (maps : List RefinementBinding)
    (lim : RefinementLimits) (e : RefinementEvidence) : FilteredDecision :=
  match readS g m with
  | .error why => .refused (loadErrorR why)
  | .ok s => match placed g m .finite with
    | .error why => .refused (loadErrorR why)
    | .ok xs =>
      let c := contextR s xs
      if filters.map Prod.fst = [] then .refused .filters
      else if filters = labelsOf (sourceFilters s.context) then
        if s.properties.isEmpty = true then
          match selectionR c with
          | some why => .refused why
          | none =>
            if maps = xs.map (fun x => bindingFor x.1.request) then
              match limitsR s.context.base (capLimits lim) e with
              | some why => .refused why
              | none => match replayCut c e with
                | some why => .refused why
                | none =>
                  if (RefineStatementV11.leaves (refinementOutcome e) (xs.map (·.1))).isEmpty then
                    if RefineStatementV11.describes g m .finite .Full (filters.map Prod.fst) none
                        c.standings s.context.base.scope (refinementOutcome e) = true then
                      .full_constrained filters c.standings (refinementOutcome e)
                    else .refused .omitted
                  else .refused .pending
            else .refused .binding
        else .refused .steps
      else .refused .filters

/-- SourceDraft.Full means no omissions. The separate, nonempty constraint
list in the claim prevents an unconstrained interpretation. -/
theorem checkCut_sound {g m labels maps lim e filters rs out}
    (ok : checkCut g m labels maps lim e = .full_constrained filters rs out) :
    filters.map Prod.fst ≠ [] ∧
    RefineStatementV11.Claim g m .finite .Full (filters.map Prod.fst) none rs [] out ∧
    RefineStatementV11.pendingOf g m .finite out = [] ∧ out = refinementOutcome e ∧
    labels = filters ∧
    ∃ (xs : List (Obligation × Option Refined)) (c : RefineContext),
      placed g m .finite = .ok xs ∧ maps = xs.map (fun x => bindingFor x.1.request) ∧
      BoundR g m .finite c.steps.context.base.scope c ∧ rs = c.standings ∧
      filters = labelsOf (sourceFilters c.steps.context) ∧ selectionR c = none ∧
      limitsR c.steps.context.base (capLimits lim) e = none ∧ replayCut c e = none := by
  unfold checkCut at ok
  split at ok <;> try contradiction
  rename_i s loaded
  split at ok <;> try contradiction
  rename_i xs placedOK
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i nonempty
  split at ok <;> try contradiction
  rename_i named
  split at ok <;> try contradiction
  rename_i steps
  split at ok <;> try contradiction
  rename_i selected
  split at ok <;> try contradiction
  rename_i boundMaps
  split at ok <;> try contradiction
  rename_i fits
  split at ok <;> try contradiction
  rename_i replayed
  split at ok <;> try contradiction
  rename_i clear
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  have b : BoundR g m .finite s.context.base.scope (contextR s xs) :=
    ⟨readR_of loaded placedOK, rfl⟩
  have h := RefineStatementV11.claim desc (replayCut_sound b (List.isEmpty_iff.mp steps) replayed)
  have empty : RefineStatementV11.pendingOf g m .finite (refinementOutcome e) = [] := by
    rw [RefineStatementV11.pendingOf, placedOK]
    exact List.isEmpty_iff.mp clear
  rw [empty] at h
  exact ⟨nonempty, h, empty, rfl, rfl, xs, contextR s xs, placedOK, boundMaps, b, rfl, named,
    selected, fits, replayed⟩

theorem checkCut_exclusive {g m a b maps maps' lim lim' e e' ks ks' rs rs' out}
    (closed : checkCut g m a maps lim e = .full_constrained ks rs .safe)
    (other : checkCut g m b maps' lim' e' = .full_constrained ks' rs' out) : out = .safe :=
  RefineStatementV11.claim_exclusive (checkCut_sound closed).2.1 (checkCut_sound other).2.1

end F0.V11.Compiled.RefineConstrained
