import RefineFeed
import ReachControls
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.RefineFeed.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``RefinementBinding, ``bindingFor, ``RefinementEvidence, ``refinementOutcome,
      ``RefinementLimits, ``RefinementError, ``RefinementDecision, ``loadErrorR,
      ``selectionR, ``stateErrorR, ``imageErrorR, ``startErrorR,
      ``traceErrorR, ``coverBudgetR, ``limitsR, ``treeErrorR,
      ``replayRefinement, ``replayRefinement_sound, ``contextR, ``checkRefinement,
      ``checkRefinement_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def limits : ReachLimits :=
  { starts := 10000, fanout := 10000, states := 10000, steps := 10000,
    bytes := 67108864, fuel := 20000000 }

def load (file : String) : IO Surface.Graph := do
  let raw ← IO.FS.readFile s!"{file}.json"
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  unless g.entry == file do throw (.userError s!"wrong entry {g.entry}")
  return g

def proposal (g : Surface.Graph) (m : String) (lim := limits) : IO Proposal := do
  match propose g m lim with
  | .error why => throw (.userError s!"{m} stopped {repr why}")
  | .ok p => return p

def safe (g : Surface.Graph) (m : String) (n : Nat) (lim := limits) : IO Proposal := do
  let p ← proposal g m lim
  let .holds t := p.2 | throw (.userError s!"{m} expected cover")
  unless t.count == n do throw (.userError s!"{m} expected {n} states, got {t.count}")
  let .accepted _ .safe := replay g m lim p | throw (.userError s!"{m} expected safe")
  IO.println s!"PASS {g.entry} {m} safe states={n} maps={p.1.length}"
  return p

def failure (g : Surface.Graph) (m : String) (expected : RefineFailure) (size : Nat) :
    IO Proposal := do
  let p ← proposal g m
  let .fails tr f := p.2 | throw (.userError s!"{m} expected failure")
  unless f = expected ∧ tr.length = size do throw (.userError s!"{m} occurrence or length")
  let .accepted _ (.refinementViolation us h) := replay g m limits p
    | throw (.userError s!"{m} expected checked violation")
  unless tr = us ∧ f = h do throw (.userError s!"{m} trace changed")
  let tag := match f with | .start _ => "start" | .step _ => "step"
  IO.println s!"PASS {g.entry} {m} {tag} ({f.at_.position},{f.at_.index}) length={size}"
  return p

def refuse (g : Surface.Graph) (m label : String) (p : Proposal) (expected : RefinementError) : IO Unit := do
  let .refused why := replay g m limits p | throw (.userError s!"accepted {m} {label}")
  unless why = expected do throw (.userError s!"{m} {label} expected {repr expected}, got {repr why}")
  IO.println s!"PASS {m} {label} refused {repr why}"

def stop (g : Surface.Graph) (m : String) (lim : ReachLimits) (expected : Stop) : IO Unit := do
  let .error why := propose g m lim | throw (.userError s!"{m} expected {repr expected}")
  unless why = expected do throw (.userError s!"{m} expected {repr expected}, got {repr why}")
  IO.println s!"PASS {m} stopped {repr why}"

def counters : IO Unit := do
  let m := "two_threads"
  let g ← load "spock/specs/increment_locked.spock"
  let (ls, e) ← safe g m 9
  let [a, b] := ls | throw (.userError "two map bindings")
  unless a.slot = ⟨2, 0⟩ ∧ b.slot = ⟨2, 1⟩ do throw (.userError "map order")
  refuse g m "swapped" ([{ a with mapPath := b.mapPath }, { b with mapPath := a.mapPath }], e) .binding
  let r ← load "spock/specs/increment_racy.spock"
  let _ ← failure r m (.step ⟨2, 0⟩) 5
  IO.println "CHECKPOINT 187 safe and 188 step (2,0)"

-- Resolved programs isolate the abstract meter. A single concrete start
-- cannot by itself trigger any of these stops.
def abstractStops (g : Surface.Graph) : IO Unit := do
  let .ok c := readR g "follows_ok" .finite | throw (.userError "cannot resolve pair")
  let [r] := c.refined | throw (.userError "expected one map")
  let zero : Act := .ret (.lit (ReachChecks.state 0))
  let twice : Act := .arms [zero, zero]
  let probe := fun (a b : Act) (lim : ReachLimits) (expected : ReachStop) => do
    let u := { r with init := 0, next := 1, table := { r.table with acts := [a, b] } }
    let .error why := BoundedReach.walk { c with refined := [u] } lim
      | throw (IO.userError s!"abstract meter expected {repr expected}")
    unless why = expected do throw (IO.userError s!"expected {repr expected}, got {repr why}")
    IO.println s!"PASS abstract stopped {repr why}"
  -- The first start matches. The second is reachable by a legal edge,
  -- but is not itself an abstract start.
  let p := { c.steps.context.base with starts := ReachChecks.values [0, 1] }
  let both := { c with steps := { c.steps with context := ⟨p, []⟩ } }
  let .ok (.refinement tr (.start k)) := BoundedReach.walk both limits
    | throw (.userError "missed second start")
  unless tr = ReachChecks.values [1] ∧ k = r.at_ do throw (.userError "wrong second start")
  IO.println "PASS second start mismatch"
  probe twice zero { limits with starts := 1 } .starts
  probe zero twice { limits with fanout := 1 } .fanout
  probe zero (.bind twice zero) { limits with steps := 2 } .steps
  probe zero (.require (.enabled twice) zero) limits .gap
  -- The same guard inside the map must not launch an unmetered action.
  let nested := Core.ite (.enabled twice) (.lit (ReachChecks.state 0)) (.lit (ReachChecks.state 1))
  let u := { r with map := 0, table := { r.table with funcs := [nested] } }
  let .error .gap := BoundedReach.walk { c with refined := [u] } limits
    | throw (.userError "nested action in map")
  IO.println "PASS nested enabled in map refused"

def pair : IO Unit := do
  let g ← load "ci/language_pairs/middle/refinement.spock"
  abstractStops g
  let m := "follows_ok"
  let _ ← safe g m 2
  let _ ← failure g "follows_bad" (.step ⟨2, 0⟩) 2
  -- Two concrete returns, one abstract init and one next per state.
  -- The edge back to the first state reuses both charged images.
  -- Fuel = one start, five call/ret pairs and two maps.
  -- Bytes = 191 binding, 40 concrete, three singleton rows, two images.
  let exact : ReachLimits := ⟨1, 1, 2, 5, 259, 13⟩
  let _ ← safe g m 2 exact
  stop g m { exact with starts := 0 } (.reach .starts)
  stop g m { exact with fanout := 0 } (.reach .fanout)
  stop g m { exact with states := 1 } (.reach .states)
  stop g m { exact with steps := 4 } (.reach .steps)
  stop g m { exact with bytes := 258 } (.reach .bytes)
  stop g m { exact with fuel := 12 } (.reach .fuel)

def forged (g : Surface.Graph) (m : String) (tr : List V) (f : RefineFailure)
    (expected : RefinementError) : IO Unit := do
  let .ok xs := placed g m .finite | throw (.userError s!"cannot resolve {m}")
  refuse g m "fault as violation"
    (xs.map (fun x => bindingFor x.1.request), .fails tr f) expected

def low : IO Unit := do
  let g ← load "controls/refine/low.spock"
  let k : Occurrence := ⟨3, 0⟩
  let five := RefinementEvidence.holds
    ((ReachChecks.values [0, 1, 2, 3, 4]).foldr (fun v t => Tree.node .leaf v t) .leaf)
  let (labels, _) ← failure g "bad_start" (.start k) 1
  refuse g "bad_start" "unsafe cover" (labels, five) .unmatchedStart
  let (ls, e) ← failure g "shared" (.step k) 3
  let .fails tr _ := e | throw (.userError "expected trace")
  unless tr = ReachChecks.values [4, 2, 0] do throw (.userError "wrong parent on revisit")
  refuse g "shared" "dropped revisit" (ls, five) .illegalEdge
  refuse g "shared" "other parent" (ls, .fails (ReachChecks.values [4, 1, 0]) (.step k)) .invalidTrace
  let _ ← safe g "stutters" 5
  let _ ← safe g "twice" 5
  let (bs, bad) ← proposal g "second"
  let .fails _ (.step i) := bad | throw (.userError "second request")
  unless i = ⟨3, 1⟩ do throw (.userError "wrong map")
  refuse g "second" "remaining request" (bs, bad) .pending
  stop g "undefined" { limits with fanout := 4 } (.reach .fanout)
  stop g "undefined" limits (.reach (.mapFault k))
  stop g "undefined_second" limits (.reach (.mapFault ⟨3, 1⟩))
  stop g "faulting_start" limits (.reach (.specInitFault k))
  stop g "faulting_branch" limits (.reach (.specNextFault k))
  stop g "too_many" limits (.reach .gap)
  stop g "one_fair" limits (.selection .fairTarget)
  stop g "excluded_step" limits (.selection .filters)
  stop g "property_first" limits (.selection .steps)
  stop g "invariant_first" limits .concrete
  stop g "unsupported" limits (.selection .unsupported)
  stop g "none" limits (.selection .noRequest)
  let _ ← safe g "no_fairness" 5
  let trail := ReachChecks.values [4, 3, 2, 1, 0]
  forged g "undefined" trail (.step k) .mapFault
  forged g "faulting_start" (ReachChecks.values [0]) (.start k) .specInitFault
  forged g "faulting_branch" trail.tail (.step k) .specNextFault
  let extra ← load "controls/refine/extras.spock"
  stop extra "stuck_illegal" limits (.reach .deadlock)
  -- Capped 3 → 4 is a stutter, but the image at 3 has a faulting next.
  stop extra "ending_stutter" limits (.reach (.specNextFault k))
  forged extra "ending_stutter" trail (.step k) .specNextFault
  stop extra "later_init_fault" limits (.reach (.specInitFault ⟨3, 1⟩))
  -- If binding reservation or the walk runs first, this would exhaust.
  stop extra "omitted" { limits with bytes := 0, starts := 0 } (.selection .omitted)

def vote : IO Unit := do
  let g ← load "spock/specs/vote_proof.spock"
  stop g "three_acceptors" limits (.reach .steps)

end F0.V11.Compiled.RefineFeed.Controls

open F0.V11.Compiled.RefineFeed.Controls in
def main : List String → IO Unit
  | ["counters"] => counters
  | ["small"] => do pair; low
  | ["vote"] => vote
  | _ => throw (.userError "expected counters, small or vote")
