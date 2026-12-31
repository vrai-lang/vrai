import BoundedReach
import CheckStep

/-! Untrusted producer. There is no search fallback and only checkStep
can turn a proposal into a decision. -/
namespace F0.V11.Compiled

inductive FeedStop where
  | program | noRules | projection
  | reach (why : ReachStop)
  deriving Repr, DecidableEq

private def refused : Refusal → FeedStop
  | .gap .fuel => .reach .fuel
  | .gap _ => .reach .gap
  | .stop .emptyStart => .reach .noStart
  | .stop .initFault | .stop (.boundFault _) | .stop (.assumptionFault _) => .reach .fault
  | _ => .program

/-- readR stores exactly the step context returned by readS. Take both
the ordered listing and the traversal from that one resolved context. -/
def feedStep (g : Surface.Graph) (m : String) (lim : ReachLimits) :
    Except FeedStop (Listing × StepEvidence) := do
  let .ok (plan, fs) := prepare g m | throw .program
  if !fs.isEmpty then throw (.reach .filters)
  if !plan.pending.isEmpty then throw (.reach .refinements)
  -- A single expectation may be omitted only for a violation. The
  -- checker decides that after replay. Nothing else may be omitted.
  match StepStatementV11.uncovered plan with
  | [] | [("expect", _)] => pure ()
  | _ => throw .projection
  let c ← (readR g m .states).mapError refused
  let some listing := c.steps.setting | throw .noRules
  if listing.names.isEmpty then throw .noRules
  let proposal ← (BoundedReach.explore c lim).mapError FeedStop.reach
  let evidence := match proposal with
    | .closed t _ rows => StepEvidence.tree t rows
    | .state tr i => .state tr i
    | .edge tr i => .edge tr i
  return (listing, evidence)

def runStepFeed (g : Surface.Graph) (m : String) (lim : ReachLimits) :
    Except FeedStop StepDecision := do
  let (listing, evidence) ← feedStep g m lim
  return checkStep g m lim.states listing evidence

end F0.V11.Compiled
