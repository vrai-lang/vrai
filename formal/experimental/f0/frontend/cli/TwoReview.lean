import Report
import TwoStatementV11
import V11TwoQuote

/-! Recheck previously unread properties against the command's original graph.
No packet or receipt is made here. The family reader only has individual property
theorems. The ordinary reader has a statement, including its own omissions. -/
namespace TwoReview
open F0.V11 Lean Elab

def scopeFor (g : Surface.Graph) (m : String) (requests : List (Occurrence × Standing))
    (asked : List (Occurrence × AskedT)) (out : TwoStatementV11.Outcome) : SourceDraft.Scope :=
  match prepare g m with
  | .error _ => .Full -- describes rejects a graph that failed to prepare
  | .ok (p, _) => StepStatementV11.scopeOf (TwoStatementV11.retained p requests
      (TwoStatementV11.pendingOf g m out) asked out)

elab "twoContext% " family:ident : term => do
  let read := if family.getId == `family then readFamilyTwo else readTwo
  let .ok c := read (← Report.source) (← Report.model) | throwError "unread properties"
  return toExpr c

/-- Compute every field of the unsigned statement from the input. In particular, even
when every new property passes, the older unanswered questions stay in scope.omitted. -/
elab "twoClaim% " outcome:term:max : term => do
  let g ← Report.source
  let m ← Report.model
  let .ok (p, fs) := prepare g m | throwError "source"
  let .ok l := listing p m | throwError "steps"
  let .ok xs := placed g m .finite | throwError "requests"
  let .ok (_, as) := answers g m | throwError "properties"
  let .ok js := pairing g m | throwError "pairing"
  let graph ← Term.elabTerm (← `(inputGraph% "graph.json")) none
  let out ← Term.elabTerm outcome (some (mkConst ``TwoStatementV11.Outcome))
  let pending := mkApp3 (mkConst ``TwoStatementV11.pendingOf) graph (toExpr m) out
  let requests := toExpr (xs.map (RefineStatementV11.Obligation.brief ·.1))
  let asked := toExpr (as.map (·.brief))
  let scope := mkApp5 (mkConst ``scopeFor) graph (toExpr m) requests asked out
  return mkAppN (mkConst ``TwoStatementV11.Claim) #[graph, toExpr m,
    scope, toExpr (SourceStatementV11.slots fs), toExpr l,
    requests, pending, asked, toExpr (js.map (·.at_)), out]

/-- The initial consequence of the closure. Check the step and refinement duties
of this same graph before adding any of its two-state properties. -/
theorem base {g m scope c all} (b : BoundTwo g m scope c)
    (free : c.temporal.refined.steps.context.constraints = [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all)
    (steps : Held c.temporal.refined.steps all) (first : opensAll c.temporal.refined = true)
    (maps : Refines c.temporal.refined all all) : SafeTwo g m scope [] [] := by
  have t := boundT_of_boundTwo b
  have r := boundR_of_boundT t
  have s := boundS_of_boundR r
  have covers := inside (c := c.temporal.refined.steps.context) starts body
  refine safeTwo_nil b ((safeT_nil t).mpr (safeR r (safeS s ?_ covers steps) covers first maps))
  refine ⟨_, boundC_of_boundS s, ?_⟩
  unfold Context.Safe
  rw [free]
  exact closed_safe starts body

end TwoReview
