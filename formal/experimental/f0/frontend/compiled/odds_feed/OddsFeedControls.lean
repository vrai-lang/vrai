import OddsFeed
import CheckBytes
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.OddsFeed.Controls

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
      ``checkOdds_sound, ``Budget, ``Limit, ``Stop, ``Candidate, ``OddsFeed.propose,
      ``OddsFeed.submit, ``OddsFeed.check] do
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

def generous : Budget := ⟨2048, 4096, 1048576, 4096, 2048⟩

-- Independent serialization of the typed cost convention, controls only.
def putRanks (b : ByteArray) : Map Nat → Except Reason ByteArray
  | .leaf => pure (b.push 0)
  | .node l v n r => do
    let left ← putRanks (b.push 1) l
    putRanks (← Wire.putNat (← Wire.putValue Wire.maxDepth left v) n) r

def encodedSize (x : Candidate) : Except Reason Nat := do
  let q : UInt8 := match x.question with
    | .almostSurely => 0 | .positivelyAll => 1 | .positivelyExists => 2
  let b := ByteArray.empty.push (if x.evidence.failingStart.isSome then 1 else 0)
  let b ← Wire.putNat (← Wire.putNat (b.push q) x.slot.position) x.slot.index
  let b ← Wire.putTree Wire.maxDepth b x.evidence.cover
  let b ← putRanks (← putRanks b x.evidence.ranks.draws) x.evidence.ranks.leads
  match x.evidence.failingStart with
  | none => return b.size
  | some v => return (← Wire.putValue Wire.maxDepth b v).size

def side (g : Surface.Graph) (m : String) (q : Question) (loss : Option V)
    (states : Nat) (b : Budget := generous) (exactBytes : Bool := false) : IO Candidate := do
  let t ← IO.monoNanosNow
  let x ← match OddsFeed.propose g m b with
    | .error why => throw (IO.userError s!"FAIL {m} proposal {repr why}")
    | .ok x => pure x
  let u ← IO.monoNanosNow
  let answer := submit g m b x
  let z ← IO.monoNanosNow
  let slot : Occurrence := ⟨3, 0⟩
  unless decide (x.slot = slot ∧ x.question = q ∧ x.evidence.cover.count = states) do
    throw (IO.userError s!"FAIL {m} slot, quantifier or state count")
  let .ok bytes := encodedSize x | throw (IO.userError s!"FAIL {m} encoding")
  unless decide (bytes ≤ b.bytes) && (!exactBytes || bytes == b.bytes) do
    throw (IO.userError s!"FAIL {m} byte accounting {bytes}")
  let detail := s!"{m} {repr q} states={states} bytes={bytes} search_us={(u-t)/1000} check_us={(z-u)/1000}"
  match answer, loss with
  | .ok (.accepted [(k, _)] (.holds [i])), none =>
    unless decide (k = slot ∧ i = slot) do throw (IO.userError "hold slot")
    IO.println s!"PASS {detail} holds"
  | .ok (.accepted [(k, _)] (.refuted i v)), some w =>
    unless decide (k = slot ∧ i = slot ∧ v = w) do throw (IO.userError "witness")
    IO.println s!"PASS {detail} refuted"
  | .error why, _ => throw (IO.userError s!"FAIL {detail} {repr why}")
  | _, _ => throw (IO.userError s!"FAIL {detail} wrong outcome")
  return x

def refusal (label : String) (actual : Except Stop OddsDecision) (expected : Stop) : IO Unit := do
  match actual with
  | .error why =>
    unless why = expected do throw (IO.userError s!"FAIL {label} expected {repr expected} got {repr why}")
    IO.println s!"PASS {label} {repr why}"
  | .ok _ => throw (IO.userError s!"FAIL {label} answered")

/- Stock answers copied from the stock fields alone in CUT30_d09a00f30b/
hosted-52748869995-1/raw.json (SHA-256 in justfile). chances.spock:18–24
AlmostSurely, PositivelyAll and PositivelyExists each have 0/ok on the
first side and 1/property on the second. All losses start at zero. -/
def pairs (g : Surface.Graph) : IO Unit := do
  -- once_only has three states and six raw outcomes, including repeats.
  -- Header + roots 7, cover 21, two two-entry rank maps 32, losing start 5.
  -- Both maps use seed, rank 0 frontier and rank 1 frontier.
  let b : Budget := ⟨3, 6, 65, 6, 1⟩
  let loss := some (state 0)
  let ok ← side g "certain_ok" .almostSurely none 2 ⟨2, 4, 37, 4, 1⟩ true
  let bad ← side g "certain_bad" .almostSurely loss 3 b true
  let less := fun b => OddsFeed.check g "certain_bad" b
  refusal "short-states" (less { b with states := 2 }) (.exhausted .states)
  IO.println "CHECKPOINT certain_ok/bad and state exhaustion"
  refusal "short-transitions" (less { b with transitions := 5 }) (.exhausted .transitions)
  refusal "short-bytes" (less { b with bytes := 64 }) (.exhausted .bytes)
  refusal "short-passes" (less { b with passes := 5 }) (.exhausted .passes)
  refusal "short-rank" (less { b with rankDepth := 0 }) (.exhausted .rankDepth)
  let omitted := { bad.evidence with cover := ok.evidence.cover }
  refusal "omitted-loss" (submit g "certain_bad" b { bad with evidence := omitted }) (.defect .closure)
  let forged := { ok.evidence with cover := bad.evidence.cover }
  refusal "borrowed-ranks" (submit g "certain_bad" b { ok with evidence := forged })
    (.defect .invalidOdds)
  refusal "other-model" (submit g "certain_bad" b ok) (.defect .closure)
  let _ ← side g "every_choice_ok" .positivelyAll none 3
  let wait ← side g "every_choice_bad" .positivelyAll loss 2
  let _ ← side g "some_choice_ok" .positivelyExists none 2
  let _ ← side g "some_choice_bad" .positivelyExists loss 2
  refusal "swapped-quantifier"
    (submit g "every_choice_bad" generous { wait with question := .positivelyExists })
    (.defect .wrongQuestion)

def run : IO Unit := do
  pairs (← graphFile "chances.json")
  -- retry_delivery.spock:28–40, stock 0/ok and 0/property under expect.
  let d ← graphFile "retry_delivery.json"
  let _ ← side d "fair_coin" .almostSurely none 2
  refusal "scheduler_can_refuse/expect" (OddsFeed.check d "scheduler_can_refuse" generous)
    (.refused .omitted)
  IO.println "chance.retry remains projected"
  let g ← graphFile "extras.json"
  let _ ← side g "two_starts" .almostSurely (some (state 2)) 2
  let test := fun m => OddsFeed.check g m generous
  refusal "invariant failure" (test "unsound") (.refused .invariant)
  -- If a return expression runs before its whole row is reserved, the
  -- division by zero would turn the first exhaustion into a fault.
  let crash := fun n => OddsFeed.check g "crash" { generous with transitions := n }
  refusal "before-action" (crash 1) (.exhausted .transitions)
  refusal "action fault" (crash 2) (.refused .concreteFault)
  -- Two winning edges belong to one random arm. Neither pays for the wait.
  match OddsFeed.check g "duplicate_hits" generous with
  | .ok (.accepted [(k, _)] (.refuted i v)) =>
    unless decide (k = ⟨3, 0⟩ ∧ i = k ∧ v = state 0) do throw (IO.userError "bad wait witness")
    IO.println "PASS duplicate_hits refuted at 0"
  | .error why => throw (IO.userError s!"FAIL duplicate_hits {repr why}")
  | _ => throw (IO.userError "FAIL duplicate_hits treated outcomes as scheduler arms")
  refusal "goal fault" (test "fault") (.refused .goalFault)
  refusal "goal gap" (test "gap_case") (.refused .gap)
  refusal "filtered" (test "cut") (.refused .filters)
  refusal "other" (test "other") (.refused .family)
  refusal "multiple" (test "many") (.refused .multiple)
  let free ← graphFile "refused.json"
  refusal "free choice" (OddsFeed.check free "picks" generous) (.refused .family)
  -- One retry arm, one rank layer per increment, 1,001 states.
  let _ ← side g "thousand" .almostSurely none 1001 ⟨1001, 2002, 32768, 1003, 1000⟩
  pure ()

end F0.V11.Compiled.OddsFeed.Controls

def main : IO Unit := F0.V11.Compiled.OddsFeed.Controls.run
