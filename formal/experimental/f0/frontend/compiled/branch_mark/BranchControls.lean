import BranchCheck
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.BranchChecks

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``BranchAnswer, ``BranchError, ``BranchDecision, ``branchOutcome,
      ``rankSize, ``markSize, ``branchSize, ``branchTest, ``treeError, ``branchError,
      ``replayBranch, ``singleBranch, ``checkBranch, ``replayBranch_sound,
      ``checkBranch_sound, ``checkBranch_exclusive] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def state (n : Int) : V := .con 0 [.int n]
def one (n : Int) : Tree := .node .leaf (state n) .leaf
def pair (n : Int) : Tree := .node (one 0) (state n) .leaf
def goalOnly (n : Int) : Marks := .ranked (.node .leaf (state n) 0 .leaf) .leaf
def reaches (n : Int) : Marks :=
  .ranked (.node (.node .leaf (state 0) 1 .leaf) (state n) 0 .leaf) .leaf
def absent : Marks := .ranked .leaf .leaf

def showAnswer : BranchAnswer → String
  | .holds => "holds"
  | .start _ => "refuted.start"
  | .path _ => "refuted.path"

def sameAnswer : BranchAnswer → BranchAnswer → Bool
  | .holds, .holds => true
  | .start v, .start w => decide (v = w)
  | .path tr, .path tr' => decide (tr = tr')
  | _, _ => false

def probe (g : Surface.Graph) (model label : String) (t : Tree) (x : Marks) (a : BranchAnswer)
    (refusal : Option BranchError := none) (echo : Occurrence := ⟨2, 0⟩) (limit : Nat := 32) : IO Unit := do
  let expected := match refusal with | some e => reprStr e | none => showAnswer a
  let result := checkBranch g model limit echo t x a
  let observed := match result with
    | .accepted k _ b => s!"{showAnswer b}@{k.position}.{k.index}"
    | .refused e => reprStr e
  let ok := match result, refusal with
    | .refused e, some why => decide (e = why)
    | .accepted k _ b, none => decide (k = echo) && sameAnswer a b
    | _, _ => false
  let msg := s!"{model} {label} expected={expected} observed={observed} states={t.count} nodes={branchSize t x a} limit={limit}"
  unless ok do throw (IO.userError msg)
  IO.println s!"PASS {msg}"

def controls : IO Unit := do
  let g ← fixture "paths.spock"
  let yes := "can_visit_ok"
  let no := "can_visit_bad"
  let start := BranchAnswer.start (state 0)
  let path := BranchAnswer.path [state 2, state 0]
  probe g yes "toggle" (pair 1) (reaches 1) .holds
  probe g no "jump" (pair 2) absent start
  probe g yes "lost-successor" (one 0) (reaches 1) .holds (some .closure)
  probe g yes "incomplete-negative" (one 0) absent start (some .closure)
  probe g no "lost-successor" (one 0) absent start (some .closure)
  probe g yes "lost-start" (one 1) (reaches 1) .holds (some .initialCoverage)
  probe g no "lost-start" (one 2) absent start (some .initialCoverage)
  probe g yes "wrong-position" (pair 1) (reaches 1) .holds (some .staleOccurrence) ⟨3, 0⟩
  probe g no "wrong-slot" (pair 2) absent start (some .staleOccurrence) ⟨2, 1⟩
  probe g yes "forged-false-start" (pair 1) (goalOnly 1) start (some .marks)
  probe g yes "empty-ranks" (pair 1) absent start (some .marks)
  probe g no "forged-true" (pair 2) (reaches 2) .holds (some .marks)
  probe g no "no-certificate" (pair 2) .leaf start (some .marks)
  probe g yes "true-start" (pair 1) (reaches 1) start (some .witness)
  probe g no "not-initial" (pair 2) absent (.start (state 2)) (some .witness)
  probe g no "false-hold" (pair 2) absent .holds (some .notAllStarts)
  probe g yes "limit" (pair 1) (reaches 1) .holds (some .limit) ⟨2, 0⟩ 6
  probe g no "limit" (pair 2) absent start (some .limit) ⟨2, 0⟩ 5
  probe g "direct" "no-property" (pair 1) absent .holds (some .unsupported)
  probe g "stays_small_ok" "closed" (pair 1) absent .holds
  let bad := "stays_small_bad"
  probe g bad "bad-endpoint" (pair 2) (reaches 2) path
  probe g bad "wrong-end" (pair 2) (reaches 2) (.path [state 0]) (some .witness)
  probe g bad "missing-prefix" (pair 2) (reaches 2) (.path [state 2]) (some .witness)
  probe g bad "wrong-edge" (pair 2) (reaches 2) (.path [state 2, state 1, state 0]) (some .witness)
  probe g bad "bad-marks" (pair 2) absent path (some .marks)
  probe g no "unjustified-false-start" (pair 2) (goalOnly 2) start (some .marks)
  probe g yes "gap" (.node .leaf (.bool false) (pair 1)) (reaches 1) .holds (some .gap)
  probe g yes "jump-tree" (pair 2) absent start (some .closure)
  probe g no "toggle-tree" (pair 1) (reaches 1) .holds (some .closure)
  let h ← fixture "corners.spock"
  let zero := goalOnly 0
  probe h "fixed" "already-there" (one 0) zero .holds
  probe h "projected" "retained-expect" (one 0) zero .holds (some .description)
  probe h "two_starts" "only-first" (pair 2) zero .holds (some .notAllStarts)
  probe h "two_starts" "second-start" (pair 2) zero (.start (state 2))
  probe h "two_starts" "missing-second" (one 0) zero .holds (some .initialCoverage)
  probe h "two_slots" "duplicate-property" (one 0) zero .holds (some .unsupported)
  probe h "with_steps" "step-duty" (one 0) zero .holds (some .unsupported)
  probe h "fair" "fairness" (one 0) zero .holds (some .unsupported)
  probe h "broken_step" "step-fault" (one 0) zero .holds (some .stateFailure)
  probe h "broken_atom" "predicate-fault" (one 0) absent start (some .predicate)
  probe h "short_path" "one-step" (pair 2) (reaches 2) path
  probe h "short_path" "overlong" (pair 2) (reaches 2)
    (.path [state 2, state 0, state 2, state 0]) (some .witness)

end F0.V11.Compiled.BranchChecks

def main : IO Unit := F0.V11.Compiled.BranchChecks.controls
