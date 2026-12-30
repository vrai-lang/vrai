import FairDeadlineStatementV11
import DeadlineGraph
import DeadlineWays
import DeadlineCut
import DeadlineReplay

/-! Experimental F0030 certificates over supplied evaluator inputs. Nothing
here binds an input, its expansion or a witness to source or an ordinary run. -/

namespace FairDeadlineCert
open F0.V11 FairDeadlineStatementV11

def complete (x : Input) (all : Tree) : Bool :=
  !x.expansion.instances.isEmpty && x.expansion.vacant.isEmpty &&
  DeadlineGraph.complete x.context x.property all

theorem complete_sound {x all} (ok : complete x all = true) :
    Checked x ∧ ∀ v, Reached x.context.base v → all.Mem v := by
  simp only [complete, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨duties, inhabited⟩, graph⟩ := ok
  have h := DeadlineGraph.complete_sound graph
  exact ⟨⟨h.free, h.starts, duties, List.isEmpty_iff.mp inhabited, h.safe, h.answers⟩, h.covered⟩

def positive (x : Input) (all : Tree) (ways : Map Way) (d : Deadline) : Bool :=
  complete x all && DeadlineWays.positive x.context x.property all ways d

theorem positive_sound {x all ways d} (ok : positive x all ways d = true) :
    Verdict x .holds := by
  simp only [positive, Bool.and_eq_true] at ok
  obtain ⟨checks, reached⟩ := complete_sound ok.1
  obtain ⟨joint, _, sat⟩ := DeadlineWays.positive_sound reached ok.2
  change Holds x
  exact ⟨checks, fun v r => (joint v r).2.2, fun σ b _ goes => sat σ b goes⟩

inductive Result where
  | accepted
  | rejected
  | exhausted
  deriving DecidableEq, Repr

/-- Charge each base successor query (including this probe) and every
returned entry, including duplicates. Reserve the calls before probing and
inspect only a bounded list prefix before measuring. This is a logical work
budget, not a bound on the internal cost of one evaluator invocation. -/
private def charge (p : Program) (calls left : Nat) (v : V) : Option Nat :=
  if calls ≤ left then
    let ws := legal.steps p v
    if (ws.drop ((left - calls) / calls)).isEmpty then
      some (left - calls * (1 + ws.length))
    else none
  else none

/-- Charge a node before descending either branch, even on a skewed tree. -/
private def chargeTree (p : Program) (calls : Nat) (left : Nat) : Tree → Option Nat
  | .leaf => some left
  | .node a v b => do
    let rest ← charge p calls left v
    let rest ← chargeTree p calls rest a
    chargeTree p calls rest b

/-- Called only after the size gate. Reserve one unit per replay position.
Per stored lasso state allow the probe, cut, diagnostic, two legality tests
and progress. Per tree node allow the probe, clean, heldAt and each goodAt.
No membership or closure assumption about the lasso is needed for charging. -/
private def workFits (work : Nat) (c : TemporalContext) (all : Tree) (l : Loop V) (m : Miss) : Bool :=
  let n := m.at_ + m.far + 1
  if n > work || !(c.refined.refined.drop work).isEmpty then false
  else
    match l.states.foldlM (charge c.base 6) (work - n) with
    | none => false
    | some left => (chargeTree c.base (3 + c.refined.refined.length) left all).isSome

/-- Only a successful cut can reach replay and allocate its ranges. There
is no way map on this path. Both checks see the same bound and indices. -/
def negative (cap work : Nat) (x : Input) (all : Tree) (history : List V) (l : Loop V)
    (m : Miss) : Result :=
  if DeadlineCut.fits cap l m && (history.drop cap).isEmpty && workFits work x.context all l m then
    match DeadlineCut.check cap x.context.base l m x.k with
    | .exhausted => .exhausted
    | .rejected => .rejected
    | .crossing | .parked =>
      if complete x all &&
          DeadlineReplay.replay ⟨x.context, [x.property]⟩ x.property.at_ history l m then
        .accepted
      else .rejected
  else .exhausted

theorem negative_checked {cap work x all history l m}
    (ok : negative cap work x all history l m = .accepted) :
    Verdict x (.refuted history m.at_ m.far l) ∧
    ∀ v, Reached x.context.base v → all.Mem v := by
  unfold negative at ok
  split at ok
  · rename_i limits
    simp only [Bool.and_eq_true] at limits
    have fits := limits.1.1
    have passed (test : Bool) (h : (if test then Result.accepted else .rejected) = .accepted) :
        test = true := by
      cases test with
      | false => cases h
      | true => rfl
    have evidence : Endpoint x.context.base l.run m.at_ m.far x.k ∧
        (complete x all && DeadlineReplay.replay ⟨x.context, [x.property]⟩
          x.property.at_ history l m) = true := by
      cases cut : DeadlineCut.check cap x.context.base l m x.k <;> rw [cut] at ok
      · refine ⟨Or.inl ((DeadlineCut.crossing_iff fits).mp cut), ?_⟩
        exact passed _ ok
      · refine ⟨Or.inr ((DeadlineCut.parked_iff fits).mp cut), ?_⟩
        exact passed _ ok
      · cases ok
      · cases ok
    obtain ⟨endpoint, both⟩ := evidence
    obtain ⟨graph, replay⟩ := (Bool.and_eq_true _ _).mp both
    obtain ⟨checks, covered⟩ := complete_sound graph
    refine ⟨?_, covered⟩
    obtain ⟨trace, _, fair, progress, j, member, _, _, valid, k, f, g, form, _, _, trigger, absent⟩ :=
      DeadlineReplay.replay_sound replay
    have same : j = x.property := List.mem_singleton.mp member
    subst j
    change Timed.within x.k (.atom x.p) (.atom x.q) = .within k f g at form
    cases form
    change Refutes x history m.at_ m.far l
    exact ⟨checks, trace, valid.behaves, valid.clean, valid.opens, valid.quiet, valid.refines,
      fun i => checks.answers _ (valid.behaves.reached i), fair, progress, trigger, absent, endpoint⟩
  · cases ok

theorem negative_sound {cap work x all history l m}
    (ok : negative cap work x all history l m = .accepted) :
    Verdict x (.refuted history m.at_ m.far l) :=
  (negative_checked ok).1

end FairDeadlineCert
