import DeadlineReplay
import V11Cert
import Lean.Util.CollectAxioms

/-! Hand-built evaluator inputs. Positions include stutters; the bound counts changes. -/

namespace F0.V11.DeadlineReplay.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def start : V := .int 0
def middle : V := .int 1
def goal : V := .int 2
def last : V := .int 3
def exitState : V := .int 4
def place : Occurrence := ⟨1, 0⟩
def atState (v : V) : Core := .op .eq [.var 0, .lit v]
def quick : JudgedP :=
  ⟨place, ⟨[atState start, atState goal], [], []⟩, .within 1 (.atom 0) (.atom 1)⟩

def model (step duty : Act) : PastContext :=
  let p : Program := ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, [start]⟩
  let fair : Fairness := ⟨⟨[], [duty], []⟩, [⟨false, 0⟩]⟩
  ⟨⟨⟨⟨⟨p, []⟩, p, none, []⟩, [], []⟩, fair, [], []⟩, [quick]⟩

def detour : Act := .ite (atState start) (.ret (.lit middle)) (.ret (.lit goal))
def late : PastContext := model detour detour
def path : Loop V := ⟨[start, start, middle, middle], goal, []⟩
def front := [start, start, middle, middle, goal]
def cut : Miss := ⟨1, 3⟩

/-- The second start also triggers. The goal is on the first disallowed change,
so the goal-free cycle branch cannot justify this acceptance. -/
theorem first_over :
    replay late place [start, middle, goal] ⟨[start, middle], goal, []⟩ ⟨0, 2⟩ = true ∧
    changed path.run 1 2 = 1 ∧ changed path.run 1 3 = 2 ∧
    quick.reads 1 (path.run 4) = true ∧ replay late place front path cut = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def direct : Act := .ret (.lit goal)
def onTime : PastContext :=
  { late with judged := [{ quick with form := .within 2 (.atom 0) (.atom 1) }] }

def earlyGoal : PastContext :=
  { late with judged := [{ quick with table := ⟨[atState start, atState middle], [], []⟩ }] }

theorem allowed :
    replay (model direct direct) place [start, goal] ⟨[start], goal, []⟩ ⟨0, 1⟩ = false ∧
    replay onTime place front path cut = false ∧
    replay earlyGoal place front path cut = false ∧
    replay late place [start, start, middle, middle] path ⟨1, 2⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- Only the goal-free loop branch applies. The history runs past its first lap. -/
def stop : Act := .require (atState start) (.ret (.lit middle))
def terminal : PastContext := model stop stop
def stuck : Loop V := ⟨[start, start], middle, []⟩
def repeated := [start, start, middle, middle, middle, middle]

theorem terminal_miss :
    terminal.base.edges middle = [] ∧ changed stuck.run 1 4 = 1 ∧
    replay terminal place repeated stuck ⟨1, 4⟩ = true ∧
    replay terminal place repeated stuck ⟨2, 3⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem exact_history :
    replay late place [start, start, middle, goal] path cut = false ∧
    replay late place [start, start, middle, goal, goal] path cut = false ∧
    replay late place [start, start, middle, middle, middle] path cut = false ∧
    replay late place (front ++ [goal]) path cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def withForm (f : Timed Nat) : PastContext := { late with judged := [{ quick with form := f }] }

/-- An always formula can genuinely fail at this index without being a deadline. -/
theorem actual_formula :
    replay late ⟨1, 1⟩ front path cut = false ∧
    replay (withForm (.always (.atom 1))) place front path cut = false ∧
    replay (withForm (.within 1 (.always (.atom 0)) (.atom 1))) place front path cut = false ∧
    replay (withForm (.within 1 (.atom 0) (.eventually (.atom 1)))) place front path cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- The fair action is defined on the cycle but fails to evaluate in the stem. -/
def partialDuty : PastContext := model detour (.ite (atState middle) .unused detour)

theorem stem_query :
    partialDuty.older.fairly path = true ∧ partialDuty.older.fairness.answered middle = false ∧
    replay partialDuty place front path cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- An enabled changing successor rules out progress by permanent stuttering,
even when the chosen fairness action is disabled. -/
def idle : PastContext := model detour stop

theorem enabled_idle :
    idle.older.fairly stuck = true ∧ goesOn idle.base stuck = false ∧
    replay idle place repeated stuck ⟨1, 4⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! Only the suffix differs from the late detour. The last state is the
source of the closing edge, outside the supplied history. -/

def cyclePath : Loop V := ⟨path.stem, goal, [last]⟩
def leave : Act := .ret (.lit exitState)
def onward (back : Act) : Act :=
  .ite (atState goal) (.arms [.ret (.lit last), leave])
    (.ite (atState last) (.arms [back, leave]) detour)
def cycling : PastContext := model (onward direct) direct
def unfair : PastContext := model (onward direct) leave

theorem fair_suffix :
    replay cycling place front cyclePath cut = true ∧
    unfair.refutes quick cyclePath cut = true ∧ unfair.older.fairly cyclePath = false ∧
    replay unfair place front cyclePath cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- The goal atom is undefined only at the source of the closing edge, after the deadline. -/
def badAtom : JudgedP :=
  { quick with table := ⟨[atState start, .ite (atState last) .unused (atState goal)], [], []⟩ }

theorem closing_predicate :
    front.all badAtom.answered = true ∧ badAtom.answered last = false ∧
    replay { cycling with judged := [badAtom] } place front cyclePath cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def invariantCheck : PastContext :=
  let p : Program := { cycling.base with
    prog := ⟨[.op .ne [.var 0, .lit last]], [onward direct], []⟩, invariants := [0] }
  let steps : StepContext := ⟨⟨p, []⟩, p, none, []⟩
  { cycling with older := { cycling.older with refined := ⟨steps, [], []⟩ } }

theorem closing_invariant :
    front.all (legal.good' invariantCheck.base) = true ∧
    invariantCheck.base.diagnostic last = .ok (some (.predicateFalse 0)) ∧
    replay invariantCheck place front cyclePath cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def noReturn : PastContext := model (onward leave) direct
def forward := cyclePath.steps.stem ++ [(goal, last)]

theorem closing_transition :
    (forward.all fun e => noReturn.base.goes e.1 e.2) = true ∧
    noReturn.base.goes last goal = false ∧
    replay noReturn place front cyclePath cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- The step predicate and the specification each forbid just the return to
the goal from the last state along this run. The refinement map is identity. -/
def guardStep : StepContext :=
  let p := cycling.base
  let pred : Core := .ite (.op .eq [.var 1, .lit last]) (.op .ne [.var 0, .lit goal]) (.lit (.bool true))
  ⟨⟨p, []⟩, { p with prog := ⟨[pred], [onward direct], []⟩ }, none, [⟨0, "noReturn", 0⟩]⟩

def spec : Refined := ⟨⟨2, 0⟩, ⟨[.var 0], [.ret (.lit start), onward leave], []⟩, 0, 0, 1, 0⟩

def withChecks (steps : StepContext) (maps : List Refined) : PastContext :=
  { cycling with older := { cycling.older with refined := ⟨steps, [], maps⟩ } }

theorem closing_step :
    (forward.all fun e => guardStep.keeps e.1 e.2) = true ∧
    guardStep.judge ⟨last, goal⟩ = .ok (some (.stepPropertyFalse 0)) ∧
    replay (withChecks guardStep []) place front cyclePath cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def mapped := withChecks cycling.older.refined.steps [spec]

theorem closing_refinement :
    spec.opens start = .ok true ∧ (forward.all fun e => mapped.older.still e.1 e.2) = true ∧
    spec.moves ⟨last, goal⟩ = .ok false ∧ replay mapped place front cyclePath cut = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``missed_at, ``replay_sound, ``first_over, ``allowed, ``terminal_miss, ``exact_history,
      ``actual_formula, ``stem_query, ``enabled_idle, ``fair_suffix, ``closing_predicate,
      ``closing_invariant, ``closing_transition, ``closing_step, ``closing_refinement] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DeadlineReplay.Controls
