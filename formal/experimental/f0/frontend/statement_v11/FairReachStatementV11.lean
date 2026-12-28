import FairReach
import SourceStatementV11

/-! Unsigned. The fairness is used on the same run as the hit, from each
start. This does not assert a fair continuation from every reachable state. -/
namespace FairReachStatementV11
open F0.V11

abbrev Details := Option Nat × List Bool × List SourceDraft.Setting

/-- Pin the bound, the ordered strengths and every setting omitted by
safety. Only the queried property and its fairness are discharged here.
An expectation remains a separate, unjudged test. -/
def describe (g : Surface.Graph) (m : String) (k : Occurrence) : Option Details := do
  let q ← FairReach.readQuestion g m
  guard (q.place == k)
  let (p, []) ← (prepare g m).toOption | none
  guard p.pending.isEmpty
  let settings := SourceDraft.omitted p
  guard (settings.filter (·.1 == "properties") == [("properties", k.position)])
  guard (settings.all fun s => ["properties", "fairness", "expect"].contains s.1)
  return (q.bound, q.fair.clauses.map (·.strong), settings)

def Claim (g : Surface.Graph) (m : String) (k : Occurrence) (d : Details) (holds : Bool) : Prop :=
  describe g m k = some d ∧ FairReach.Claim g m k holds

end FairReachStatementV11
