import BehaviorCheck
import StepBehavior
import BranchMany

/-! A negative answer is indexed by the original graph and model. Each
constructor carries the existing claim for exactly the displayed witness.
The searcher's projection to a singleton never enters these checks. -/
namespace F0.V11.Compiled.JointViolation
open Surface (Graph)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

inductive Checked (g : Graph) (m : String) where
  | linear (k : Occurrence) (l : Loop V)
      (valid : ∃ scope steps lists pending, BehaviorStatementV11.Claim g m scope [] steps []
        lists pending (.refuted k l))
  | edge (rules : Listing) (i : Nat) (tr : List V)
      (valid : ∃ scope pending, StepStatementV11.Claim g m scope [] (some rules)
        pending (.stepViolation tr (.stepPropertyFalse i)))
  | branch (k : Occurrence) (e : Failing)
      (valid : ∃ scope steps pending asked keys, BranchStatementV11.Claim g m scope [] steps []
        pending asked [] keys (.refuted k e))

variable {g : Graph} {m : String}

def linear (c : BehaviorContext) (bound : BoundB g m c.program.scope c)
    (k : Occurrence) (l : Loop V) (cover : Option Tree) : Except String (Checked g m) := do
  let .ok (plan, []) := prepare g m | throw "linear plan"
  let d := StepBehavior.duties c
  let out := BehaviorStatementV11.Outcome.refuted k l
  let scope := StepStatementV11.scopeOf (BehaviorStatementV11.retained plan [] [] d.lists out)
  if desc : BehaviorStatementV11.describes g m scope [] d.steps [] d.lists c.program.scope out = true then
    if bad : brokenT c.temporal k l = true then
      if sees : checkViewsB c cover = none then
        return .linear k l ⟨_, _, _, _, BehaviorStatementV11.claim desc
          (violationB bound (checkViewsB_sound sees) bad)⟩
      else throw "missing views"
    else throw "linear witness"
  else throw "linear description"

def edge (s : StepContext) (bound : BoundS g m s.context.base.scope s)
    (i : Nat) (tr : List V) : Except String (Checked g m) := do
  let .ok (plan, []) := prepare g m | throw "step plan"
  let some rules := s.setting | throw "missing step rules"
  if i ≥ rules.names.length then throw "step index"
  let scope := StepStatementV11.scopeOf (StepStatementV11.uncovered plan)
  if desc : StepStatementV11.describes g m scope [] (some rules) s.context.base.scope = true then
    if bad : brokenS s tr (.stepPropertyFalse i) = true then
      return .edge rules i tr ⟨_, _, StepStatementV11.claim
        (out := .stepViolation tr (.stepPropertyFalse i)) desc (violationS bound bad)⟩
    else throw "step witness"
  else throw "step description"

/-- Branch refutation requires the entire closed graph as well as the
failed formula. In particular, a start alone cannot show unreachability. -/
def branch (c : BranchContext) (bound : BoundW g m c.base.scope c)
    (k : Occurrence) (t : Tree) (x : Marks) (e : Failing) : Except String (Checked g m) := do
  let .ok (plan, []) := prepare g m | throw "branch plan"
  let d := BranchMany.duties c
  let out := BranchStatementV11.Outcome.refuted k e
  let scope := StepStatementV11.scopeOf (BranchStatementV11.retained plan [] [] d.asked out)
  let base := c.older.older.refined
  if desc : BranchStatementV11.describes g m scope [] d.steps [] d.asked [] d.keys c.base.scope out = true then
    if ok : base.steps.context.constraints.isEmpty = true ∧ c.base.starts.all t.has = true ∧
        clean c.base t t = true ∧ t.every base.steps.heldAt = true ∧
        opensAll base = true ∧ t.every (goodR base t) = true ∧ failsW c k t x e = true then
      return .branch k e (by
        obtain ⟨free, starts, body, edges, first, rest, bad⟩ := ok
        have bp := boundP_of_boundW bound
        have bt := boundT_of_boundP bp
        have br := boundR_of_boundT bt
        have bs := boundS_of_boundR br
        have state : base.steps.context.Safe := by
          unfold Context.Safe
          rw [List.isEmpty_iff.mp free]
          exact closed_safe starts body
        have steps := safeS bs ⟨_, boundC_of_boundS bs, state⟩ (inside starts body) edges
        have safe := safeR br steps (inside starts body) first rest
        have older := (safeP_nil bp).mpr ((safeT_nil bt).mpr safe)
        exact ⟨_, _, _, _, _, BranchStatementV11.claim desc (violationW bound older starts body bad)⟩)
    else throw "branch witness"
  else throw "branch description"

end F0.V11.Compiled.JointViolation
