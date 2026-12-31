import FairDeadlineOrigin
import FairDeadlineCert

/-! Experimental F0030. The driver must supply the original parser graph and
derive Selection from the original request and the independent ordinary
result, never from the candidate. In particular, two valid cuts of one
history need not identify the same ordinary result. The driver must retain
the exact returned request with the outcome. -/

namespace FairDueSeal
open Surface F0.V11 FairDeadlineStatementV11

inductive Candidate where
  | positive (all : Tree) (ways : Map Way) (ranks : Deadline)
  | negative (all : Tree) (history : List V) (lasso : Loop V) (cut : Miss)

def Candidate.outcome : Candidate → Outcome
  | .positive .. => .holds
  | .negative _ history l m => .refuted history m.at_ m.far l

def Candidate.validate (x : Input) (s : Selection) : Candidate → FairDeadlineCert.Result
  | .positive all ways ranks =>
    if FairDeadlineCert.positive x all ways ranks then .accepted else .rejected
  | .negative all history l m => FairDeadlineCert.negative s.cap s.work x all history l m

theorem Candidate.validate_sound {x s c} (ok : Candidate.validate x s c = .accepted) :
    Checked x ∧ Verdict x c.outcome := by
  cases c with
  | positive all ways ranks =>
    change (if FairDeadlineCert.positive x all ways ranks then
      FairDeadlineCert.Result.accepted else .rejected) = .accepted at ok
    split at ok
    · rename_i passed
      have h : Holds x := FairDeadlineCert.positive_sound passed
      exact ⟨h.checked, h⟩
    · cases ok
  | negative all history l m =>
    have h : Refutes x history m.at_ m.far l :=
      (FairDeadlineCert.negative_checked (cap := s.cap) (work := s.work) (x := x)
        (all := all) (history := history) (l := l) (m := m) ok).1
    exact ⟨h.checked, h⟩

inductive Result where
  | unsupported
  | exhausted
  | invalid
  | accepted (request : BoundRequest) (outcome : Outcome)

/-- Run the certificate's size and work gates before comparing histories.
Only the source reader supplies the input, property position and request. -/
def check (g : Graph) (s : Selection) (c : Candidate) : Result :=
  match readDeadline g s.model with
  | none => .unsupported
  | some y =>
    match c.validate y.input s with
    | .exhausted => .exhausted
    | .rejected => .invalid
    | .accepted =>
      if c.outcome.ordinary y.input.place = s.ordinary then
        .accepted (y.bind g s) c.outcome
      else .invalid

theorem check_sound {g s c r out} (ok : check g s c = .accepted r out) :
    Claim g s r out := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i y read
  split at ok <;> try contradiction
  rename_i passed
  split at ok
  · rename_i same
    cases ok
    exact ⟨y, read, rfl, same, Candidate.validate_sound passed⟩
  · cases ok

end FairDueSeal
