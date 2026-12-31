import OddsCheck
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.OddsControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``OddsEvidence, ``oddsOutcome, ``OddsLimits, ``OddsError,
      ``OddsDecision, ``loadErrorD, ``settingsD, ``askedD,
      ``selectionD, ``coverBudgetD, ``rankBudgetD, ``limitsD,
      ``stateErrorD, ``goalErrorD, ``treeErrorD, ``checkCoverD,
      ``rejectedD, ``replayOdds, ``replayOdds_sound, ``checkOdds,
      ``checkOdds_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def graphFile (path : String) : IO Surface.Graph := do
  match Lean.Json.parse (← IO.FS.readFile path) >>= Surface.decodeGraph with
  | .ok g => pure g
  | .error err => throw (.userError s!"{path}: {err}")

def state (n : Int) : V := .con 0 [.int n]
def slot : Occurrence := ⟨3, 0⟩
def small : OddsLimits := ⟨3, 12⟩

def pair (a b : V) : Tree := .node .leaf a (.node .leaf b .leaf)
def ranks (a b : V) : Map Nat := .node .leaf a 1 (.node .leaf b 0 .leaf)
def single (v : V) : Map Nat := .node .leaf v 0 .leaf

def retry : OddsEvidence :=
  ⟨pair (state 0) (state 1), ⟨ranks (state 0) (state 1), .leaf⟩, none⟩

def toss : OddsEvidence :=
  ⟨.node (.node .leaf (state 0) .leaf) (state 1) (.node .leaf (state 2) .leaf),
   ⟨retry.ranks.draws, ranks (state 0) (state 2)⟩, some (state 0)⟩

inductive Expected where
  | holds
  | fails (start : V)
  | refused (why : OddsError)

def matchesExpected : Expected → OddsDecision → Bool
  | .holds, .accepted [(k, _)] (.holds [i]) => decide (k = slot ∧ i = slot)
  | .fails v, .accepted [(k, _)] (.refuted i w) => decide (k = slot ∧ i = slot ∧ v = w)
  | .refused a, .refused b => decide (a = b)
  | _, _ => false

def label : OddsDecision → String
  | .accepted _ (.holds _) => "full holds"
  | .accepted _ (.refuted _ (.con 0 [.int n])) => s!"full refuted at n={n}"
  | .accepted _ _ => "unexpected verdict"
  | .refused why => s!"refused {repr why}"

def expect (g : Surface.Graph) (m name : String) (q : Question) (e : OddsEvidence)
    (want : Expected) (lim : OddsLimits := small) (k : Occurrence := slot) : IO Unit := do
  let got := checkOdds g m k q lim e
  unless matchesExpected want got do
    throw (IO.userError s!"FAIL {m}/{name} {label got}")
  IO.println s!"PASS {m}/{name} {label got}"

/- chances.spock:3-7,10-11,16-19. Retry has a descending outcome from
zero on every toss. In once_only the draw of 2 leads to permanent loss. -/
def checkpoint (g : Surface.Graph) : IO Unit := do
  expect g "certain_ok" "retry" .almostSurely retry .holds
  expect g "certain_bad" "absorbing-loss" .almostSurely toss (.fails (state 0))
  expect g "certain_bad" "missing-loss" .almostSurely { toss with cover := retry.cover }
    (.refused .closure)
  expect g "certain_bad" "forged-retry" .almostSurely { retry with cover := toss.cover }
    (.refused .invalidOdds)
  IO.println "CHECKPOINT retry and permanent loss separated"

/- chances.spock:5-13,19-24. The optional wait is a second choice.
For the universal question there is no rank for state zero. For the
existential one the other choice suffices. -/
def choices (g : Surface.Graph) : IO Unit := do
  let wait : OddsEvidence := ⟨retry.cover, ⟨single (state 1), .leaf⟩, some (state 0)⟩
  let win : OddsEvidence := ⟨retry.cover, ⟨.leaf, retry.ranks.draws⟩, none⟩
  let miss : OddsEvidence := ⟨pair (state 0) (state 2), ⟨.leaf, .leaf⟩, some (state 0)⟩
  expect g "every_choice_ok" "positive" .positivelyAll { retry with cover := toss.cover } .holds
  expect g "every_choice_bad" "wait" .positivelyAll wait (.fails (state 0))
  expect g "some_choice_ok" "can-draw" .positivelyExists win .holds
  expect g "some_choice_bad" "miss" .positivelyExists miss (.fails (state 0))
  expect g "every_choice_bad" "swapped" .positivelyExists win (.refused .wrongQuestion)
  expect g "every_choice_bad" "flattened" .positivelyAll retry (.refused .invalidOdds)
  expect g "certain_bad" "non-start" .almostSurely { toss with failingStart := some (state 2) }
    (.refused .notStart)
  expect g "certain_ok" "false-failure" .almostSurely { retry with failingStart := some (state 0) }
    (.refused .winningStart)
  expect g "certain_ok" "wrong-slot" .almostSurely retry (.refused .wrongSlot) small ⟨3, 1⟩
  expect g "certain_ok" "no-start" .almostSurely { retry with cover := .node .leaf (state 1) .leaf }
    (.refused .initialCoverage)
  expect g "certain_bad" "states" .almostSurely toss (.refused .stateLimit) ⟨2, 12⟩
  expect g "certain_ok" "steps" .almostSurely retry (.refused .stepLimit) ⟨2, 1⟩
  let deep := (List.range 129).foldl (fun t _ => Tree.node t (state 0) .leaf) .leaf
  expect g "certain_ok" "depth" .almostSurely { retry with cover := deep }
    (.refused .depthLimit) ⟨130, 300⟩
  let tooMany := Map.node retry.ranks.draws (state 2) 2 .leaf
  expect g "certain_ok" "ranks" .almostSurely { retry with ranks := ⟨tooMany, .leaf⟩ }
    (.refused .rankLimit) ⟨2, 12⟩

/- Scratch suffix to chances.spock in justfile. The invariant fails on 1
away from the losing start. The two starts are 1 (goal) and 2 (lost). -/
def extras (g : Surface.Graph) : IO Unit := do
  expect g "unsound" "false-invariant" .almostSurely toss (.refused .invariant)
  expect g "cut" "filtered" .almostSurely retry (.refused .filters)
  expect g "empty_cut" "empty-filter" .almostSurely retry (.refused .filters)
  expect g "other" "temporal" .almostSurely retry (.refused .family)
  expect g "many" "pending" .almostSurely retry (.refused .multiple)
  expect g "fault" "goal" .almostSurely retry (.refused .goalFault)
  expect g "gap_case" "goal" .almostSurely retry (.refused .gap)
  expect g "crash" "action" .almostSurely retry (.refused .concreteFault)
  expect g "vacant" "empty-init" .almostSurely retry (.refused .emptyStart)
  expect g "init_fault" "init" .almostSurely retry (.refused .initFault)
  expect g "empty_steps" "empty-steps" .almostSurely retry (.refused .steps)
  let both : OddsEvidence :=
    ⟨pair (state 1) (state 2), ⟨single (state 1), single (state 2)⟩, none⟩
  expect g "two_starts" "only-first" .almostSurely both (.refused .notAllStarts)
  expect g "two_starts" "second" .almostSurely { both with failingStart := some (state 2) }
    (.fails (state 2))

/- v11_prob/controls/refused.spock:18-39,58-113. Use the two actual
states and the positive retry certificate. Picking an outcome freely
does not establish the chance claim, even next to a genuine draw. -/
def unsupported (g : Surface.Graph) : IO Unit := do
  let a := V.con 0 [.con 0 []]
  let b := V.con 0 [.con 1 []]
  let e : OddsEvidence := ⟨pair a b, ⟨ranks a b, .leaf⟩, none⟩
  let k : Occurrence := ⟨2, 0⟩
  expect g "picks" "arbitrary" .almostSurely e (.refused .family) small k
  expect g "picks_beside_a_draw" "nested" .almostSurely e (.refused .family) small k
  expect g "draws_at_the_start" "random-init" .almostSurely e (.refused .family) small k
  expect g "mixed_kinds" "mixed" .almostSurely e (.refused .family) small k
  expect g "fair" "fairness" .almostSurely e (.refused .fairness) small k
  expect g "viewed" "view" .almostSurely e (.refused .reduction) small k

/- retry_delivery.spock:11-25,28-40. The scheduler can refuse but
expect at slot 4 remains open (V11ProbTargets.lean:65). -/
def delivery (g : Surface.Graph) : IO Unit := do
  let a := V.con 0 [.bool false]
  let b := V.con 0 [.bool true]
  expect g "fair_coin" "retry" .almostSurely ⟨pair a b, ⟨ranks a b, .leaf⟩, none⟩ .holds
  expect g "scheduler_can_refuse" "expect-open" .almostSurely
    ⟨pair a b, ⟨single b, single a⟩, some a⟩ (.refused .omitted)

end F0.V11.Compiled.OddsControls

open F0.V11.Compiled.OddsControls in
def main : IO Unit := do
  let g ← graphFile "chances.json"
  checkpoint g
  choices g
  extras (← graphFile "extras.json")
  unsupported (← graphFile "refused.json")
  delivery (← graphFile "retry_delivery.json")
