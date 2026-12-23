import SourceFamily
import FiniteCheck

namespace SourceDraft
open SourceSem Frontend.Finite

def outcome (w : Witness) : Outcome :=
  match w.failure with
  | none => .safe
  | some f => .violation w.states f

-- Only the benchmark uses this full-scope witness format. Search is
-- untrusted. Replay uses the same bound context as symbolic induction.
def replay (g : Surface.Graph) (m : String) (w : Witness) : Bool :=
  decide (w.policy = policy ∧ w.omitted = []) &&
    F0.Canonical.check g m .full (match w.failure with
      | none => F0.Canonical.closure w.states
      | some f => F0.Canonical.trace w.states f)

theorem checkedGraph {g m w} (ok : replay g m w) : result g m .full (outcome w) := by
  simp only [replay,Bool.and_eq_true] at ok
  have h := ok.2
  unfold outcome
  cases he : w.failure with
  | none =>
    rw [he] at h
    exact F0.Canonical.finiteSafe (states := w.states) h
  | some f =>
    rw [he] at h
    exact F0.Canonical.finiteViolation h

end SourceDraft
