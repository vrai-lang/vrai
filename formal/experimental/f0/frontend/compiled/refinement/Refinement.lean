import RefineStatementV11
import V11RefineCert

/-! Finite, unfiltered refinement replay on the original source graph.
Only the controls import a parser or search. No model-specific proof terms. -/
namespace F0.V11.Compiled

open Surface (Graph)
open RefineStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

/-- A redundant label for comparison with a caller's requested bindings.
Only the source supplies executable maps, target declarations and actions. -/
structure RefinementBinding where
  slot : Occurrence
  specPath : List String
  mapPath : List String
  specFile : String
  mapFile : String
  initFile : String
  nextFile : String
  deriving DecidableEq

def bindingFor (q : Request) : RefinementBinding :=
  ⟨q.at_, q.written.spec.segments.map (·.text), q.written.map.segments.map (·.text),
    q.specFile, q.mapFile, q.initFile, q.nextFile⟩

inductive RefinementEvidence where
  | holds (cover : Tree)
  | fails (reverseTrace : List V) (failure : RefineFailure)

def refinementOutcome : RefinementEvidence → Outcome
  | .holds _ => .safe
  | .fails tr f => .refinementViolation tr f

/-- Typed input. Framing and wall time belong to the bounded caller.
Count raw transitions (including duplicates) for a cover and hops for a witness. -/
structure RefinementLimits where
  states : Nat
  steps : Nat

inductive RefinementError where
  | source | gap | emptyStart | noRequest | fairTarget | unsupported
  | filters | steps | binding | pending | omitted
  | stateLimit | stepLimit | depthLimit
  | initialCoverage | closure | invariant | deadlock | concreteFault
  | mapFault | specInitFault | specNextFault | unmatchedStart | illegalEdge
  | wrongOccurrence | invalidTrace
  deriving DecidableEq, Repr

inductive RefinementDecision where
  | refused (why : RefinementError)
  | accepted (requests : List (Occurrence × Standing)) (out : Outcome)

def loadErrorR : Refusal → RefinementError
  | .stop .emptyStart => .emptyStart
  | .gap _ => .gap
  | _ => .source

def selectionR (c : RefineContext) : Option RefinementError :=
  if c.steps.context.base.starts.isEmpty then some .emptyStart
  else if c.steps.setting.isSome then some .steps
  else if c.standings.isEmpty then some .noRequest
  else if c.standings.any (fun r => decide (r.2 = .fair)) then some .fairTarget
  else if c.standings.all (fun r => decide (r.2 = .selected)) &&
      decide (c.refined.map (·.at_) = c.standings.map Prod.fst) then none
  else some .unsupported

def stateErrorR (p : Program) (v : V) : Option RefinementError :=
  match p.diagnostic v with
  | .ok none => none
  | .ok (some (.predicateFalse _)) => some .invariant
  | .ok (some .deadlock) => some .deadlock
  | .gap _ => some .gap
  | _ => some .concreteFault

/-- Classify a failed replay only. A fault, including one in an alternative
of a spec action, must never become evidence of a missing start or edge. -/
def imageErrorR (c : RefineContext) (v : V) : Option RefinementError :=
  c.refined.findSome? fun r =>
    match r.imageOf v with
    | .fault => some .mapFault
    | .gap _ => some .gap
    | .ok a => match r.after a with
      | .fault => some .specNextFault
      | .gap _ => some .gap
      | .ok _ => none

def startErrorR (c : RefineContext) : Option RefinementError :=
  c.refined.findSome? fun r => match r.starts with
    | .fault => some .specInitFault
    | .gap _ => some .gap
    | .ok _ => none

def traceErrorR (c : RefineContext) (tr : List V) (f : RefineFailure) : RefinementError :=
  let last : SourceSem.Res (Option Occurrence) := match tr, f with
    | [v], .start _ => c.opens v
    | w :: v :: _, .step _ => c.moves ⟨v, w⟩
    | _, _ => .ok none
  let why : RefinementError := match last with
    | .ok (some k) => if k = f.at_ then .invalidTrace else .wrongOccurrence
    | _ => .invalidTrace
  (startErrorR c <|> tr.findSome? (imageErrorR c)).getD why

/-- Stop before the unbounded tree traversals on oversized or skewed input. -/
def coverBudgetR (p : Program) : Nat → RefinementLimits → Tree →
    Except RefinementError RefinementLimits
  | _, left, .leaf => .ok left
  | 0, _, .node .. => .error .depthLimit
  | depth + 1, left, .node l v r => do
    if left.states == 0 then throw .stateLimit
    let n := (legal.steps p v).length
    if n > left.steps then throw .stepLimit
    let rest ← coverBudgetR p depth ⟨left.states - 1, left.steps - n⟩ l
    coverBudgetR p depth rest r

def limitsR (p : Program) (lim : RefinementLimits) : RefinementEvidence → Option RefinementError
  | .holds t => match coverBudgetR p 128 lim t with
    | .error why => some why
    | .ok _ => none
  | .fails tr _ =>
    if tr.length > lim.states then some .stateLimit
    else if tr.length > lim.steps + 1 then some .stepLimit
    else none

def treeErrorR (t : Tree) (bad : V → Option RefinementError) (fallback : RefinementError) :
    RefinementError :=
  match t with
  | .leaf => fallback
  | .node l v r => (bad v).getD (treeErrorR l bad (treeErrorR r bad fallback))

def replayRefinement (c : RefineContext) : RefinementEvidence → Option RefinementError
  | .holds t =>
    let p := c.steps.context.base
    if p.starts.all t.has = true then
      if clean p t t = true then
        if opensAll c = true then
          if t.every (goodR c t) = true then none
          else some (treeErrorR t (imageErrorR c) .illegalEdge)
        else some ((startErrorR c <|> p.starts.findSome? (imageErrorR c)).getD .unmatchedStart)
      else some (treeErrorR t (stateErrorR p) .closure)
    else some .initialCoverage
  | .fails tr f =>
    match tr.findSome? (stateErrorR c.steps.context.base) with
    | some why => some why
    | none => if brokenR c tr f = true then none else some (traceErrorR c tr f)

theorem replayRefinement_sound {g m} {c : RefineContext} {e}
    (bound : BoundR g m .finite c.steps.context.base.scope c)
    (free : c.steps.context.constraints = [] ∧ c.steps.properties = [])
    (ok : replayRefinement c e = none) :
    RefineStatementV11.Verdict g m .finite c.steps.context.base.scope (refinementOutcome e) := by
  cases e with
  | holds t =>
    simp only [replayRefinement] at ok
    split at ok <;> try contradiction
    rename_i starts
    split at ok <;> try contradiction
    rename_i body
    split at ok <;> try contradiction
    rename_i opened
    split at ok <;> try contradiction
    exact closedR (all := t) bound free starts body opened (by assumption)
  | fails tr f =>
    simp only [replayRefinement] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact violationR bound (by assumption)

def contextR (s : StepContext) (xs : List (Obligation × Option Refined)) : RefineContext :=
  ⟨s, xs.map fun x => (x.1.request.at_, x.1.standing), xs.filterMap (·.2)⟩

/-- Factor readR into readS and placed so the labels and the executable
context use exactly the same placement. No program supplied by the caller. -/
def checkRefinement (g : Graph) (m : String) (labels : List RefinementBinding)
    (lim : RefinementLimits) (e : RefinementEvidence) : RefinementDecision :=
  match readS g m with
  | .error why => .refused (loadErrorR why)
  | .ok s => match placed g m .finite with
    | .error why => .refused (loadErrorR why)
    | .ok xs =>
      let c := contextR s xs
      if s.context.constraints.isEmpty = true then
        if s.properties.isEmpty = true then
          match selectionR c with
          | some why => .refused why
          | none =>
            if labels = xs.map (fun x => bindingFor x.1.request) then
              match limitsR s.context.base lim e with
              | some why => .refused why
              | none => match replayRefinement c e with
                | some why => .refused why
                | none =>
                  if (RefineStatementV11.leaves (refinementOutcome e) (xs.map (·.1))).isEmpty then
                    if RefineStatementV11.describes g m .finite .Full [] none c.standings
                        s.context.base.scope (refinementOutcome e) = true then
                      .accepted c.standings (refinementOutcome e)
                    else .refused .omitted
                  else .refused .pending
            else .refused .binding
        else .refused .steps
      else .refused .filters

theorem checkRefinement_sound {g m labels lim e rs out}
    (ok : checkRefinement g m labels lim e = .accepted rs out) :
    RefineStatementV11.Claim g m .finite .Full [] none rs [] out ∧
    RefineStatementV11.pendingOf g m .finite out = [] ∧ out = refinementOutcome e ∧
    ∃ (xs : List (Obligation × Option Refined)) (c : RefineContext),
      placed g m .finite = .ok xs ∧ labels = xs.map (fun x => bindingFor x.1.request) ∧
      BoundR g m .finite c.steps.context.base.scope c ∧ rs = c.standings ∧
      selectionR c = none ∧ limitsR c.steps.context.base lim e = none ∧ replayRefinement c e = none := by
  unfold checkRefinement at ok
  split at ok <;> try contradiction
  rename_i s loaded
  split at ok <;> try contradiction
  rename_i xs placedOK
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i steps
  split at ok <;> try contradiction
  rename_i selected
  split at ok <;> try contradiction
  rename_i labelsOK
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
  have h := RefineStatementV11.claim desc (replayRefinement_sound b
    ⟨List.isEmpty_iff.mp filters, List.isEmpty_iff.mp steps⟩ replayed)
  have empty : RefineStatementV11.pendingOf g m .finite (refinementOutcome e) = [] := by
    rw [RefineStatementV11.pendingOf, placedOK]
    exact List.isEmpty_iff.mp clear
  rw [empty] at h
  exact ⟨h, empty, rfl, xs, contextR s xs, placedOK, labelsOK, b, rfl, selected, fits, replayed⟩

end F0.V11.Compiled
