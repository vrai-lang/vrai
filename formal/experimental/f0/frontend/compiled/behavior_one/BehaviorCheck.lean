import BehaviorStatementV11
import V11BehaviorCert

/-! One property under the model's expanded fairness, on a decoded graph.
The only selection is a source occurrence. No action table, view, binder
assignment, formula or proposed result crosses the evidence boundary. -/
namespace F0.V11.Compiled

open Surface (Graph)
open BehaviorStatementV11 (Lists Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

inductive BehaviorEvidence where
  | holds (cover : Tree) (products : Products)
  | refuted (loop : Loop V) (cover : Option Tree)

inductive BehaviorError where
  | limit | program | filters | steps | refinement | emptyStart
  | selection | unreadFairness | unsupportedProperty | vacant | description
  | initialCoverage | closure | refinementStart | refinementStep
  | continuation | product | missingCover | extraCover | viewFault | viewGap
  | edge | unfair | lasso
  deriving DecidableEq, Repr

inductive BehaviorDecision where
  | refused (why : BehaviorError)
  | accepted (lists : Lists) (out : Outcome)

def behaviorLists (c : BehaviorContext) : Lists :=
  ⟨c.asks, c.owes, c.model.expansion.instances, c.model.expansion.vacant, c.model.views⟩

def behaviorOutcome (k : Occurrence) : BehaviorEvidence → Outcome
  | .holds .. => .holds [k] []
  | .refuted l _ => .refuted k l

/-- The bound applies separately to supplied cover nodes and lasso states. -/
def behaviorSize : BehaviorEvidence → Nat
  | .holds t _ => t.count
  | .refuted l none => l.states.length
  | .refuted l (some t) => max l.states.length t.count

def selectionError (c : BehaviorContext) (k : Occurrence) : Option BehaviorError :=
  if !c.owes.isEmpty then some .refinement
  else if c.program.starts.isEmpty then some .emptyStart
  else if !c.model.expansion.vacant.isEmpty then some .vacant
  else match c.asks with
    | [(at_, .selected _)] => if at_ = k then none else some .selection
    | [(_, .unfair _)] => some .unreadFairness
    | [(_, _)] => some .unsupportedProperty
    | _ => some .selection

def checkCoverB (c : BehaviorContext) (t : Tree) : Option BehaviorError :=
  if c.program.starts.all t.has = true then
    if clean c.program t t = true then none else some .closure
  else some .initialCoverage

theorem checkCoverB_sound {c t} (ok : checkCoverB c t = none) :
    c.program.starts.all t.has = true ∧ Clean c.program t t := by
  unfold checkCoverB at ok
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i body
  exact ⟨first, body⟩

/-- Diagnostics only, after the whole-tree view check failed. -/
def viewError (c : BehaviorContext) (t : Tree) : BehaviorError :=
  let f := c.model.expansion.fairness
  if t.every (fun v => f.clauses.all fun a => match f.changes a v with
    | .gap _ => false
    | _ => true) then .viewFault else .viewGap

def checkViewsB (c : BehaviorContext) (cover : Option Tree) : Option BehaviorError :=
  if c.model.views = [] then
    if cover.isSome then some .extraCover else none
  else match cover with
    | none => some .missingCover
    | some t => match checkCoverB c t with
      | some why => some why
      | none => if c.sees t = true then none else some (viewError c t)

theorem checkViewsB_sound {c cover} (ok : checkViewsB c cover = none) : c.Sees := by
  unfold checkViewsB at ok
  split at ok
  · exact seesB_plain (by assumption)
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i closed
  split at ok <;> try contradiction
  obtain ⟨first, body⟩ := checkCoverB_sound closed
  exact seesB first body (by assumption)

def productError (c : TemporalContext) (t : Tree) (p : Products) : BehaviorError :=
  match p with
  | .parts [] => .product
  | .whole proof | .parts (proof :: _) =>
    if closes c t proof.ways then .product else .continuation

def lassoError (c : TemporalContext) (l : Loop V) : BehaviorError :=
  if !(l.steps.states.all fun e => c.base.goes e.1 e.2) then .edge
  else if !c.fairly l then .unfair
  else .lasso

def replayBehavior (c : BehaviorContext) (k : Occurrence) : BehaviorEvidence → Option BehaviorError
  | .holds t p => match checkCoverB c t with
    | some why => some why
    | none =>
      if opensAll c.fair.whole = true then
        if t.every (goodR c.fair.whole t) = true then
          if provesB c.temporal k t p = true then none else some (productError c.temporal t p)
        else some .refinementStep
      else some .refinementStart
  | .refuted l cover =>
    if brokenT c.temporal k l = true then checkViewsB c cover
    else some (lassoError c.temporal l)

theorem replayBehavior_sound {g m} {c : BehaviorContext} {k e} (bound : BoundB g m c.program.scope c)
    (free : c.refined.steps.context.constraints = [] ∧ c.refined.steps.properties = [])
    (ok : replayBehavior c k e = none) :
    BehaviorStatementV11.Verdict g m c.program.scope (behaviorOutcome k e) := by
  cases e with
  | holds t p =>
    simp only [replayBehavior] at ok
    split at ok <;> try contradiction
    rename_i closed
    split at ok <;> try contradiction
    rename_i opened
    split at ok <;> try contradiction
    rename_i refines
    split at ok <;> try contradiction
    rename_i proved
    obtain ⟨first, body⟩ := checkCoverB_sound closed
    exact propertyB bound (closedB bound free first body opened refines).1 first body proved
  | refuted l cover =>
    simp only [replayBehavior] at ok
    split at ok <;> try contradiction
    rename_i broken
    exact violationB bound (checkViewsB_sound ok) broken

def checkBehavior (g : Graph) (m : String) (k : Occurrence) (limit : Nat) (e : BehaviorEvidence) :
    BehaviorDecision :=
  if behaviorSize e ≤ limit then
    match readB g m with
    | .error _ => .refused .program
    | .ok c =>
      if c.refined.steps.context.constraints.isEmpty = true then
        if c.refined.steps.properties.isEmpty = true then
          match selectionError c k with
          | some why => .refused why
          | none =>
            if BehaviorStatementV11.describes g m .Full [] none [] (behaviorLists c)
                c.program.scope (behaviorOutcome k e) = true then
              match replayBehavior c k e with
              | some why => .refused why
              | none => .accepted (behaviorLists c) (behaviorOutcome k e)
            else .refused .description
        else .refused .steps
      else .refused .filters
  else .refused .limit

theorem checkBehavior_sound {g m k limit e lists out}
    (ok : checkBehavior g m k limit e = .accepted lists out) :
    BehaviorStatementV11.Claim g m .Full [] none [] lists [] out ∧
    out = behaviorOutcome k e ∧ behaviorSize e ≤ limit ∧
    ∃ c : BehaviorContext, BoundB g m c.program.scope c ∧ lists = behaviorLists c ∧
      selectionError c k = none ∧ replayBehavior c k e = none := by
  unfold checkBehavior at ok
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i c rd
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i steps
  split at ok <;> try contradiction
  rename_i selected
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i replayed
  cases ok
  have b : BoundB g m c.program.scope c := ⟨rd, rfl⟩
  have h := BehaviorStatementV11.claim desc (replayBehavior_sound b
    ⟨List.isEmpty_iff.mp filters, List.isEmpty_iff.mp steps⟩ replayed)
  have new : (behaviorOutcome k e).old = false := by cases e <;> rfl
  have clear := (BehaviorStatementV11.recover_full new h).2.1
  rw [clear] at h
  exact ⟨h, rfl, size, c, b, rfl, selected, replayed⟩

end F0.V11.Compiled
