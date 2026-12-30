import DeadlineCut
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.DeadlineCut.Controls

set_option Elab.async false
set_option maxRecDepth 65536

def start : V := .int 0
def armed : V := .int 1
def middle : V := .int 2
def finish : V := .int 3
def absent : V := .int 4

def program (initial : V) (step : Act) : Program :=
  ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, [initial]⟩

def here (v : V) : Core := .op .eq [.var 0, .lit v]

def misses (p : Program) (l : Loop V) (x : Miss) (k : Nat) (trigger goal : V) : Bool :=
  (Timed.within k (.atom 0) (.atom 1)).misses p
    (fun i v => v.same (if i = 0 then trigger else goal)) l x

def toggle := program start (.ite (here start) (.ret (.lit armed)) (.ret (.lit start)))
def cycle : Loop V := ⟨[], start, [armed]⟩

/-- Both edges are real. The cycle proves a miss even with no prefix steps. -/
theorem cycle_gap :
    toggle.goes start armed = true ∧ toggle.goes armed start = true ∧
    goesOn toggle cycle = true ∧ misses toggle cycle ⟨0, 0⟩ 2 start absent = true ∧
    check 5 toggle cycle ⟨0, 0⟩ 2 = .rejected ∧
    check 5 toggle cycle ⟨0, 2⟩ 2 = .rejected ∧
    check 5 toggle cycle ⟨0, 3⟩ 2 = .crossing ∧
    check 5 toggle cycle ⟨0, 4⟩ 2 = .rejected := by
  decide +kernel

def chain := program start
  (.ite (here start) (.ret (.lit armed))
    (.ite (here armed) (.ret (.lit middle)) (.ret (.lit finish))))

def delayed : Loop V := ⟨[start, armed, armed, armed, middle], finish, []⟩

/-- Ignore the change into the trigger and both subsequent idle steps. -/
theorem zero_budget :
    changed delayed.run 1 2 = 0 ∧ changed delayed.run 1 3 = 1 ∧
    check 6 chain delayed ⟨1, 2⟩ 0 = .rejected ∧
    check 6 chain delayed ⟨1, 3⟩ 0 = .crossing ∧
    misses chain delayed ⟨1, 3⟩ 0 armed middle = true ∧
    check 6 chain delayed ⟨1, 4⟩ 0 = .rejected := by
  decide +kernel

/-- The same crossing is valid for both goals. Only the later goal allows a miss. -/
theorem goal_boundary :
    changed delayed.run 1 3 = 1 ∧ delayed.run 4 = middle ∧
    changed delayed.run 1 4 = 2 ∧ delayed.run 5 = finish ∧
    ¬ (check 6 chain delayed ⟨1, 4⟩ 1 = .crossing ∧
       misses chain delayed ⟨1, 4⟩ 1 armed middle = true) ∧
    (check 6 chain delayed ⟨1, 4⟩ 1 = .crossing ∧
     misses chain delayed ⟨1, 4⟩ 1 armed finish = true) := by
  decide +kernel

def idle : Loop V := ⟨[], start, []⟩
def stopped := program start (.ret (.lit start))

/-- An explicit self-loop is terminal. Neither the trigger nor the first
arrival at a terminal state forces the choice of parking offset. -/
theorem terminal :
    stopped.edges start = [start] ∧
    (check 1 stopped idle ⟨0, 0⟩ 0 = .parked ∧ misses stopped idle ⟨0, 0⟩ 0 start absent = true) ∧
    ¬ (check 1 stopped idle ⟨0, 0⟩ 0 = .parked ∧ misses stopped idle ⟨0, 0⟩ 0 start start = true) ∧
    check 6 chain delayed ⟨1, 4⟩ 2 = .parked ∧
    check 9 chain delayed ⟨1, 7⟩ 2 = .parked := by
  decide +kernel

def enabled := program start (.arms [.ret (.lit start), .ret (.lit armed)])

/-- The observed idle edge cannot hide a changing exit. -/
theorem enabled_idle :
    start ∈ enabled.edges start ∧ armed ∈ enabled.edges start ∧
    goesOn enabled idle = false ∧ check 1 enabled idle ⟨0, 0⟩ 0 = .rejected := by
  decide +kernel

theorem limits :
    check 0 stopped idle ⟨0, 0⟩ 0 = .exhausted ∧
    check 1 toggle cycle ⟨0, 0⟩ 2 = .exhausted ∧
    check 5 chain delayed ⟨0, 0⟩ 0 = .exhausted ∧
    check 8 chain delayed ⟨1, 7⟩ 2 = .exhausted ∧
    check 5 toggle cycle ⟨1000000000, 0⟩ 2 = .exhausted ∧
    check 5 toggle cycle ⟨0, 1000000000⟩ 2 = .exhausted := by
  decide +kernel

open Lean in
run_cmd do
  for root in [``fits_iff, ``exhausted_iff, ``before_iff, ``crossing_iff, ``parked_iff,
      ``parked_budget, ``crossing_sound, ``parked_sound, ``cycle_gap, ``zero_budget,
      ``goal_boundary, ``terminal, ``enabled_idle, ``limits] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DeadlineCut.Controls
