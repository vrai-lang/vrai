import V11Recurrence
import SourceStatementV11

/-! Unsigned. One implication on admitted fair runs. Even an impossible
premise does not establish recurrence without that premise. -/
namespace RecurrenceStatementV11
open F0.V11 Recurrence

inductive Premise where
  | unknown | witnessed | impossible
  deriving DecidableEq

def possible (c : ConfinedContext) (r : Rule) : Prop :=
  ∃ σ, c.context.Behaves σ ∧ c.fairness.Fair σ ∧ r.Assumes σ

/-- Only explicit stutter guards can use the stationary witness. -/
def Evidence (g : Surface.Graph) (m : String) (k : Occurrence) (c : ConfinedContext) (r : Rule) :
    Premise → Prop
  | .unknown => True
  | .witnessed => readWith true g m c k = some r ∧ possible c r
  | .impossible => ¬ possible c r

abbrev Details := List SourceDraft.Setting × List SourceDraft.Setting × List Occurrence

/-- Scope is computed from the effective declarations. A sibling keeps
both settings open. Requests have their own accounting and are refused. -/
def describe (g : Surface.Graph) (m : String) (k : Occurrence) : Option Details := do
  let (p, fs) ← (prepare g m).toOption
  guard (!fs.isEmpty && p.pending.isEmpty)
  let places := (← (queries p).toOption).map (·.at_)
  guard (places.contains k)
  let left := (SourceDraft.omitted p).filter fun s =>
    !(places == [k] && (s == ("properties", k.position) || s.1 == "fairness"))
  return (left, SourceStatementV11.slots fs, places)

def Claim (g : Surface.Graph) (m : String) (k : Occurrence) (d : Details) (p : Premise) : Prop :=
  describe g m k = some d ∧ ∃ (c : ConfinedContext) (r : Rule), BoundQ g m c.base.scope c ∧
    readRule g m c k = some r ∧ r.Holds c ∧ Evidence g m k c r p

end RecurrenceStatementV11
