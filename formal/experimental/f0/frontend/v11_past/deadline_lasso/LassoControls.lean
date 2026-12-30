import MissLasso
import V11Cert
import Lean.Util.CollectAxioms

namespace F0.V11.MissLasso.Tests

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def initial : V := .int 0
def armed : V := .int 1
def waiting : V := .int 2
def goal : V := .int 3
def bridge : V := .int 4
def entry : V := .int 5
def turn : V := .int 6

def here (v : V) : Core := .op .eq [.var 0, .lit v]
def edge (v w : V) : Act := .require (here v) (.ret (.lit w))

def flow (closing : V) : Act :=
  .arms [edge initial armed, edge armed waiting, edge waiting goal, edge goal bridge,
    edge bridge entry, edge entry turn, edge turn closing]

def deadline : JudgedP :=
  ⟨⟨0, 0⟩, ⟨[here armed, here goal], [], []⟩, .within 1 (.atom 0) (.atom 1)⟩

def contextFor (start : V) (step duty : Act) (j : JudgedP) : PastContext :=
  let p : Program := ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, [start]⟩
  let f : Fairness := ⟨⟨[], [duty], []⟩, [⟨true, 0⟩]⟩
  let c : TemporalContext := ⟨⟨⟨⟨p, []⟩, p, none, []⟩, [], []⟩, f, [], []⟩
  ⟨c, [j]⟩

def duty : Act := .ret (.lit entry)
def model := contextFor initial (flow entry) duty deadline
def cut : Miss := ⟨1, 2⟩
def front := [initial, armed, waiting, goal]
def cycle : Loop V := ⟨[], entry, [turn]⟩
def full : Loop V := ⟨front ++ [bridge], entry, [turn]⟩

/-- No entries for the start, trigger, waiting state or second cycle state. -/
def route (rank : Nat) (l : Loop V) : Map Way :=
  .node (.node .leaf goal (.step rank bridge) .leaf) bridge (.step 1 entry)
    (.node .leaf entry (.loop l) .leaf)

def ways := route 2 cycle

/-- The goal is first seen on change two, one change too late. The strong
action is taken on the closing edge. Both links after the cut are needed. -/
theorem late_goal :
    changed full.run 1 2 = 2 ∧ deadline.truth 1 (full.run 3) = .ok true ∧
    model.older.fairness.took ⟨true, 0⟩ turn entry = true ∧
    make 7 model deadline cut front ways = .ok full :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem stutters :
    make 8 model deadline ⟨1, 3⟩ [initial, armed, armed, waiting, goal] ways =
      .ok ⟨[initial, armed, armed, waiting, goal, bridge], entry, [turn]⟩ ∧
    make 8 model deadline ⟨1, 3⟩ [initial, armed, waiting, waiting, goal] ways =
      .ok ⟨[initial, armed, waiting, waiting, goal, bridge], entry, [turn]⟩ :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def park : Loop V := ⟨[], armed, []⟩
def parked : Map Way := .node .leaf armed (.loop park) .leaf
def terminal := contextFor armed (edge initial armed) (.ret (.lit armed)) deadline

theorem terminal_trigger :
    terminal.base.edges armed = [] ∧ deadline.truth 0 armed = .ok true ∧
    make 1 terminal deadline ⟨0, 0⟩ [armed] parked = .ok park ∧
    make 3 terminal deadline ⟨2, 0⟩ [armed, armed, armed] parked =
      .ok ⟨[armed, armed], armed, []⟩ :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem invalid_history :
    make 7 model deadline cut [] ways = .error .history ∧
    make 7 model deadline cut (front ++ [goal]) ways = .error .history ∧
    make 7 model deadline cut [initial, armed, initial, goal] ways = .error .rejected ∧
    make 7 model deadline ⟨2, 1⟩ front ways = .error .rejected :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem broken_links :
    make 7 model deadline cut front .leaf = .error .missing ∧
    make 7 model deadline cut front (.node .leaf goal (.step 2 bridge) .leaf) = .error .missing ∧
    make 7 model deadline cut front (route 1 cycle) = .error .inconsistent ∧
    make 7 model deadline cut front (route 2 ⟨[], turn, [entry]⟩) = .error .inconsistent ∧
    make 7 model deadline cut front (route 2 ⟨[entry], entry, [turn]⟩) = .error .inconsistent :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def redirected := contextFor initial (flow bridge) duty deadline

theorem changed_closing_edge :
    redirected.base.goes entry turn = true ∧ redirected.base.goes turn entry = false ∧
    make 7 redirected deadline cut front ways = .error .inconsistent :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def enabled := contextFor armed (flow entry) (.ret (.lit armed)) deadline

theorem enabled_idle :
    enabled.older.fairly park = true ∧ goesOn enabled.base park = false ∧
    make 1 enabled deadline ⟨0, 0⟩ [armed] parked = .error .rejected :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def stemOnly := contextFor initial (flow entry) (.ret (.lit bridge)) deadline

theorem stem_fairness :
    stemOnly.older.fairness.took ⟨true, 0⟩ goal bridge = true ∧
    stemOnly.refutes deadline full cut = true ∧ stemOnly.older.fairly full = false ∧
    make 7 stemOnly deadline cut front ways = .error .inconsistent :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- Empty-list access faults at the bridge only. In particular the cycle
is fair and the prefix alone answers both kinds of queries. -/
def fault : Core := .op .head [.lit (.list [])]
def badDuty := contextFor initial (flow entry) (.ite (here bridge) (.ret fault) duty) deadline
def badGoal : JudgedP :=
  { deadline with table := ⟨[here armed, .ite (here bridge) fault (here goal)], [], []⟩ }
def badAtom := contextFor initial (flow entry) duty badGoal

theorem suffix_faults :
    front.all badDuty.older.fairness.answered = true ∧
    badDuty.older.fairness.changes ⟨true, 0⟩ bridge = .fault ∧
    badDuty.older.fairly full = true ∧ badDuty.refutes deadline full cut = true ∧
    make 7 badDuty deadline cut front ways = .error .rejected ∧
    front.all badGoal.answered = true ∧ badGoal.truth 1 bridge = .fault ∧
    make 7 badAtom badGoal cut front ways = .error .rejected :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem limits :
    make 7 model deadline ⟨1, 1000000000⟩ front ways = .error .limit ∧
    make 3 model deadline cut front ways = .error .limit ∧
    make 5 model deadline cut front ways = .error .limit ∧
    make 6 model deadline cut front ways = .error .limit :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``Route.start, ``attach_before, ``attach_after, ``valid_sound, ``make_sound,
      ``late_goal, ``stutters, ``terminal_trigger, ``invalid_history, ``broken_links,
      ``changed_closing_edge, ``enabled_idle, ``stem_fairness, ``suffix_faults, ``limits] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.MissLasso.Tests
