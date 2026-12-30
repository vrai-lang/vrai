import FairDeadlineCert
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Supplied evaluator data only. The initial state a can go to b or out.
The displayed cycle closes from b to a. Only out is terminal. -/

namespace FairDeadlineCert.Controls
open F0.V11 FairDeadlineStatementV11

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def a : V := .int 0
def b : V := .int 1
def out : V := .int 2
def here (v : V) : Core := .op .eq [.var 0, .lit v]
def yes : Core := .lit (.bool true)
def never : Core := .lit (.bool false)
def leave : Act := .ret (.lit out)
def step : Act := .ite (here a) (.arms [.ret (.lit b), leave])
  (.ite (here b) (.ret (.lit a)) leave)

def fixture (q : Core) (action : Act := step) (inv : Core := yes)
    (constraints : List Constraint := []) : Input :=
  let p : Program := ⟨.full, ⟨[inv], [step], []⟩, 0, [0], .int, false, false, none, [a]⟩
  let c : TemporalContext := ⟨⟨⟨⟨p, constraints⟩, p, none, []⟩, [], []⟩, .none, [], []⟩
  let e : Expansion := ⟨⟨[], [action], []⟩, 0, [⟨1, 0⟩], [⟨⟨1, 0⟩, false, [], []⟩]⟩
  ⟨c, e, ⟨0, 0⟩, "deadline", ⟨[here a, q], [], []⟩, 2, 0, 1⟩

def immediate := fixture yes
def neverGoal := fixture never
def states : Tree := .node (.node .leaf a .leaf) b (.node .leaf out .leaf)
def short : Tree := .node .leaf a (.node .leaf b .leaf)
def cycle : Loop V := ⟨[], a, [b]⟩
def ways : Map Way := .node (.node .leaf a (.loop cycle) .leaf) b (.step 1 a)
  (.node .leaf out (.loop ⟨[], out, []⟩) .leaf)
def ranks : Deadline := ⟨2, .node .leaf a 0 .leaf⟩
def front := [a, b, a, b]
def mark : Miss := ⟨0, 3⟩

def replay (x : Input) (tr : List V) (l : Loop V) (m : Miss) : Bool :=
  DeadlineReplay.replay ⟨x.context, [x.property]⟩ x.property.at_ tr l m

theorem holds : Verdict immediate .holds :=
  positive_sound (x := immediate) (all := states) (ways := ways) (d := ranks) (by decide +kernel)

theorem refutes : Verdict neverGoal (.refuted front 0 3 cycle) :=
  negative_sound (cap := 5) (work := 100) (x := neverGoal) (all := states)
    (history := front) (l := cycle) (m := mark) (by decide +kernel)

/-- Endpoint.crossing must be the first change above k. All three wrong
cuts would pass replay alone on this goal-free, progressing cycle. -/
theorem crossing :
    replay neverGoal [a] cycle ⟨0, 0⟩ = true ∧
    replay neverGoal [a, b, a] cycle ⟨0, 2⟩ = true ∧
    replay neverGoal (front ++ [a]) cycle ⟨0, 4⟩ = true ∧
    negative 5 100 neverGoal states [a] cycle ⟨0, 0⟩ = .rejected ∧
    negative 5 100 neverGoal states [a, b, a] cycle ⟨0, 2⟩ = .rejected ∧
    negative 5 100 neverGoal states front cycle mark = .accepted ∧
    negative 5 100 neverGoal states (front ++ [a]) cycle ⟨0, 4⟩ = .rejected := by decide +kernel

/-- Endpoint.parked and Refutes.exactTrace. Keep the repeated initial
state and the nonzero trigger index. Only the exit to out permits parking. -/
theorem parked :
    let l : Loop V := ⟨[a, a], out, []⟩
    negative 5 100 neverGoal states [a, a, out] l ⟨1, 1⟩ = .accepted ∧
    negative 5 100 neverGoal states [a, out] l ⟨1, 1⟩ = .rejected ∧
    negative 5 100 neverGoal states [a, b, out] l ⟨1, 1⟩ = .rejected := by decide +kernel

/-- Size exhaustion precedes replay, including huge indices and a history
or stored lasso too long even when the advertised endpoint fits. -/
theorem size_limit :
    negative 3 100 neverGoal states front cycle mark = .exhausted ∧
    negative 5 100 neverGoal states [] cycle ⟨0, 1000000000⟩ = .exhausted ∧
    negative 4 100 neverGoal states (front ++ [a]) cycle mark = .exhausted ∧
    negative 4 100 neverGoal states front ⟨front, a, []⟩ mark = .exhausted := by decide +kernel

/-- Work exhaustion. Four positions, 6*(3+2) lasso units and 3*(3+2+2)
graph units. Even an invalid cut cannot run with no work. -/
theorem work_limit :
    negative 5 54 neverGoal states front cycle mark = .exhausted ∧
    negative 5 55 neverGoal states front cycle mark = .accepted ∧
    negative 5 0 neverGoal states [a] cycle ⟨0, 0⟩ = .exhausted := by decide +kernel

/-- Holds.closed and Refutes.fair. The older context drops the duty to
leave. The same ways and lasso would pass there. All queries are defined. -/
theorem dropped_fairness :
    let x := fixture yes leave
    let y := fixture never leave
    complete x states = true ∧ complete y states = true ∧
    DeadlineWays.positive x.older x.property states ways ranks = true ∧
    DeadlineReplay.replay ⟨y.older, [y.property]⟩ y.property.at_ front cycle mark = true ∧
    positive x states ways ranks = false ∧
    negative 5 100 y states front cycle mark = .rejected := by decide +kernel

/-- Refutes needs no global ways. At out the return duty is enabled but
impossible. It is taken on the closing edge of the actual witness. -/
theorem trapped_branch :
    let x := fixture never (.ret (.lit a))
    x.context.base.edges out = [out] ∧
    x.context.fairness.changes ⟨false, 0⟩ out = .ok [a] ∧
    DeadlineWays.covers x.context states ways = false ∧
    negative 5 100 x states front cycle mark = .accepted := by decide +kernel

/-- Graph coverage on both signs. Ways and replay alone miss the deletion. -/
theorem missing_branch :
    DeadlineWays.positive immediate.context immediate.property short ways ranks = true ∧
    replay neverGoal front cycle mark = true ∧
    positive immediate short ways ranks = false ∧
    negative 5 100 neverGoal short front cycle mark = .rejected := by decide +kernel

def rejectedBoth (x y : Input) : Prop :=
  complete x states = false ∧ complete y states = false ∧
  positive x states ways ranks = false ∧ negative 5 100 y states front cycle mark = .rejected

def constrained (q : Core) := fixture q (constraints := [⟨⟨.state, 0, "always"⟩, 0⟩])

/-- Checked.free. Even a constraint whose predicate is always true is forbidden. -/
theorem free :
    ¬ Checked (constrained never) ∧ rejectedBoth (constrained yes) (constrained never) := by
  refine ⟨fun h => List.cons_ne_nil _ _ h.free, ?_⟩
  unfold rejectedBoth
  decide +kernel

def empty (q : Core) : Input := { fixture q with expansion := Expansion.none }

/-- Checked.duties. No instances and no written clauses, hence no vacancies. -/
theorem duties : ¬ Checked (empty never) ∧ rejectedBoth (empty yes) (empty never) := by
  refine ⟨fun h => h.duties rfl, ?_⟩
  unfold rejectedBoth
  decide +kernel

def vacant (q : Core) : Input :=
  let x := fixture q
  { x with expansion := { x.expansion with written := [⟨1, 0⟩, ⟨1, 1⟩] } }

/-- Checked.inhabited. The first clause still has its instance. -/
theorem inhabited : ¬ Checked (vacant never) ∧ rejectedBoth (vacant yes) (vacant never) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact (by decide +kernel : (vacant never).expansion.vacant ≠ []) h.inhabited
  · unfold rejectedBoth
    decide +kernel

def unsafeBranch (q : Core) := fixture q (inv := .op .ne [.var 0, .lit out])

/-- Checked.safe. Only the off-path invariant fails. -/
theorem diagnostic :
    replay (unsafeBranch never) front cycle mark = true ∧
    ¬ Checked (unsafeBranch never) ∧ rejectedBoth (unsafeBranch yes) (unsafeBranch never) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro h
    have r : Reached (unsafeBranch never).context.base out :=
      .step (v := a) (.start List.mem_cons_self) (by decide +kernel)
    have safe : (unsafeBranch never).context.base.Safe := h.safe.1.1
    exact (by decide +kernel : (unsafeBranch never).context.base.diagnostic out ≠ .ok none) (safe out r)
  · unfold rejectedBoth
    decide +kernel

def faulty (q : Core) := fixture q (.ite (here out) (.ret (.op .head [.list []])) step)

/-- Checked.answers, fairness conjunct. Only the off-prefix duty faults. -/
theorem fairness_fault :
    replay (faulty never) front cycle mark = true ∧
    ¬ Checked (faulty never) ∧ rejectedBoth (faulty yes) (faulty never) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro h
    have r : Reached (faulty never).context.base out :=
      .step (v := a) (.start List.mem_cons_self) (by decide +kernel)
    obtain ⟨ws, answer⟩ := (h.answers out r).2 ⟨false, 0⟩ List.mem_cons_self
    have fault : (faulty never).context.fairness.changes ⟨false, 0⟩ out = .fault := by decide +kernel
    rw [fault] at answer
    cases answer
  · unfold rejectedBoth
    decide +kernel

def idle : Loop V := ⟨[a], b, []⟩
def stalled : Input := { fixture never (.ret (.var 0)) with k := 0 }

/-- Refutes.progress. A fair, legal crossing followed by permanent
stuttering at b, which still has an exit back to a. -/
theorem progress :
    complete stalled states = true ∧ stalled.context.fairly idle = true ∧
    DeadlineCut.check 5 stalled.context.base idle ⟨0, 1⟩ stalled.k = .crossing ∧
    negative 5 100 stalled states [a, b] idle ⟨0, 1⟩ = .rejected ∧
    ¬ Verdict stalled (.refuted [a, b] 0 1 idle) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  change Refutes stalled _ _ _ _ at h
  obtain ⟨m, le, event⟩ := h.progress 1
  have fixed (i : Nat) (hi : 1 ≤ i) : idle.run i = b := by
    cases i with
    | zero => cases hi
    | succ n => simp [idle, Loop.run, Loop.after]
  rw [fixed (m + 1) (by omega), fixed m le] at event
  exact event.elim (fun ne => ne rfl) (fun dead =>
    (by decide : a ≠ b) (dead a (by decide +kernel)))

/-- Refutes.trigger. Change t to the non-trigger b. The history and the
first crossing three changes later still match the cycle exactly. -/
theorem trigger :
    DeadlineCut.check 5 neverGoal.context.base cycle ⟨1, 3⟩ neverGoal.k = .crossing ∧
    negative 5 100 neverGoal states (front ++ [a]) cycle ⟨1, 3⟩ = .rejected ∧
    ¬ Verdict neverGoal (.refuted (front ++ [a]) 1 3 cycle) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro h
  change Refutes neverGoal _ _ _ _ at h
  exact (by decide +kernel : neverGoal.property.truth neverGoal.p (cycle.run 1) ≠ .ok true) h.trigger

open Lean in
run_cmd do
  for root in [``complete_sound, ``positive_sound, ``negative_checked, ``negative_sound, ``holds, ``refutes, ``crossing,
      ``parked, ``size_limit, ``work_limit, ``dropped_fairness, ``trapped_branch, ``missing_branch, ``free, ``duties,
      ``inhabited, ``diagnostic, ``fairness_fault, ``progress, ``trigger] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end FairDeadlineCert.Controls
