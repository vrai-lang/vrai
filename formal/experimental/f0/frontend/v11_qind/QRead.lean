import V11Behavior
import V11Two

/-! Read a single occurrence for induction. The behavior reader decides the
transition system and all the fair actions. The two-state reader expands the
formula with its own bound variables, independently of the fairness binders. -/
namespace F0.V11.QInd
open Surface

def read (g : Graph) (m : String) (k : Occurrence) : Option (TemporalContext × JudgedTwo) := do
  let b ← (readB g m).toOption
  guard (b.model.views.isEmpty && b.model.expansion.vacant.isEmpty)
  let all ← (behaviors g m).toOption
  let a ← all.answers.find? fun a => decide (a.query.at_ = k)
  guard a.unread
  let (plan, _) ← (prepare g m).toOption
  let .ok (env, defs, owner) := scene plan m | none
  let state ← declAt env owner
  let .ok j := judgedOfTwo env defs state a.query | none
  return (b.temporal, j)

/-- The full positive result for the selected property, including definedness
at every reachable state and a fair continuation from every such state. -/
def Holds (g : Graph) (m : String) (k : Occurrence) : Prop :=
  ∃ c j, read g m k = some (c, j) ∧ j.at_ = k ∧ (TwoContext.mk c [j]).Holds j

/-- An actual violating behavior under the same expanded fairness. -/
def Broken (g : Graph) (m : String) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c j, read g m k = some (c, j) ∧ j.at_ = k ∧ (TwoContext.mk c [j]).Refutes j l.run

end F0.V11.QInd
