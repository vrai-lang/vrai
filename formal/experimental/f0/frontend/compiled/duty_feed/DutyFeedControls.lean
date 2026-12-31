import DutyFeed
import V11RefineSearch
import CheckBytes
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.StepBehavior

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Evidence, ``Result, ``Reason, ``duties,
      ``emptyFairness, ``slots, ``productError, ``replay,
      ``replay_sound, ``steps_sound, ``checkRead, ``check,
      ``check_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.Compiled.StepBehavior

namespace F0.V11.Compiled.DutyFeed.Controls
open StepBehavior

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.any (·.path == file) do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def requireTest (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {name}")
  IO.println s!"PASS {name}"
  (← IO.getStdout).flush


private def checked (g : Surface.Graph) (m : String) (lim : DutyFeed.Limits := {}) : IO DutyFeed.Proposal := do
  let start ← IO.monoMsNow
  let p ← match propose lim g m with
    | .error why => throw (IO.userError s!"{m} producer refused {repr why}")
    | .ok p => pure p
  let middle ← IO.monoMsNow
  let b := p.remaining
  let sizes := p.evidence.products.map fun (_, ps) => match ps with
    | .whole _ => 1
    | .parts xs => xs.length
  IO.println s!"SEARCH {m} states={p.states} edges={p.edges} parts={sizes} remaining bytes={b.bytes} units={b.units} work={b.work} vectors={b.vectors} ms={middle-start}"
  (← IO.getStdout).flush
  let result := DutyCheck.check g m p.evidence
  match result with
  | .error why => throw (IO.userError s!"{m} checker refused {repr why}")
  | .ok r =>
    let finish ← IO.monoMsNow
    IO.println s!"SHARED {m} ms={finish-middle}"
    (← IO.getStdout).flush
    let .ok prior := StepBehavior.check g m p.evidence
      | throw (IO.userError s!"{m} mismatch, legacy refused")
    let old ← IO.monoMsNow
    IO.println s!"CHECK {m} old_ms={old-finish} keys={r.keys.length} fairness={r.lists.model.length} ms={finish-middle} total_ms={finish-start}"
    requireTest s!"{m} holds" (decide (finish-start ≤ 30000 ∧ prior.keys = r.keys ∧ r.keys.length = sizes.length))
    return p

private def refused (g : Surface.Graph) (m : String) (lim : DutyFeed.Limits) (want : Stop) : IO Unit := do
  match run lim g m with
  | .ok _ => throw (IO.userError s!"{m} expected refusal {repr want}")
  | .error why => requireTest s!"{m} expected={repr want} actual={repr why}" (decide (want = why))

private def reject (g : Surface.Graph) (m : String) (e : StepBehavior.Evidence) (want : StepBehavior.Reason) : IO Unit := do
  let start ← IO.monoMsNow
  let .error why := DutyCheck.check g m e | throw (IO.userError s!"{m} accepted forged evidence")
  let fast ← IO.monoMsNow
  let .error prior := StepBehavior.check g m e | throw (IO.userError s!"{m} legacy accepted")
  let old ← IO.monoMsNow
  requireTest s!"checker {m} expected={repr want} actual={repr why} new_ms={fast-start} old_ms={old-fast}"
    (decide (want = why ∧ why = prior))

def cycle : IO Unit := do
  -- Recipe cycle.spock. Both occurrences of always(small) hold. One bare
  -- vector plus two guesses per occurrence. Three leaves zero at slot 2.
  let g ← fixture "cycle.spock"
  let lim : DutyFeed.Limits := {}
  let p ← checked g "cycle" { lim with budget := { lim.budget with vectors := 5 } }
  let e := p.evidence
  let [a,b] := e.products | throw (IO.userError "expected two occurrences")
  requireTest "exact vector budget, both raw edges" (p.remaining.vectors == 0 && p.edges == 2)
  refused g "cycle" { lim with budget := { lim.budget with vectors := 3 } }
    (.exhausted "properties[1] at 4, conjunct 0" "vectors")
  -- Full payload stops immediately before the last product when one
  -- octet or allocation unit is removed. Invert the quarter reservation.
  let payload := 50331648 - p.remaining.bytes
  let need := fun (n : Nat) => n * 4 / 3
  let atBytes : DutyFeed.Limits := { lim with budget := { lim.budget with bytes := need payload } }
  let _ ← checked g "cycle" atBytes
  refused g "cycle" { lim with budget := { lim.budget with bytes := need (payload - 1) } }
    (.exhausted "properties[1] at 4, conjunct 0" "bytes")
  let unitLimit := 67108864 - p.remaining.units
  let _ ← checked g "cycle" { lim with budget := { lim.budget with units := unitLimit } }
  refused g "cycle" { lim with budget := { lim.budget with units := unitLimit - 1 } }
    (.exhausted "properties[1] at 4, conjunct 0" "units")
  reject g "cycle" { e with products := [b,a] } .order
  reject g "cycle" { e with products := [a] } .missing
  let (k, .parts [proof]) := b | throw (IO.userError "cycle parts")
  reject g "cycle" { e with products := [a,b,b] } .extra
  reject g "cycle" { e with products := [a,(k, .parts [])] } .product
  reject g "cycle" { e with states := .leaf } .starts
  reject g "cycle" { e with states := .node .leaf (.con 0 [.int 0]) .leaf } .closure
  -- An unsplit certificate for the same one-conjunct second occurrence.
  let mixed := { e with products := [a,(k, .whole proof)] }
  requireTest "whole after parts holds on both" <|
    match StepBehavior.check g "cycle" mixed, DutyCheck.check g "cycle" mixed with
    | .ok r, .ok s => decide (r.keys = s.keys)
    | _, _ => false
  reject g "cycle" { e with products := [a,(k, .whole { proof with ways := .leaf })] } .continuation
  let broken := (k, Products.parts [{ proof with ways := .leaf }])
  reject g "cycle" { e with products := [a,broken] } .continuation
  reject g "cycle" { e with products := [a,(k, .parts [{ proof with arcs := [] }])] } .product
  reject g "filtered" e .constraints
  reject g "unsafe_goal" e .product
  let _ ← checked g "double_step"
  refused g "double_step" { lim with budget := { lim.budget with work := 20000 } }
    (.exhausted "flips" "step applications")
  refused g "cycle" { lim with steps := 1 } (.exhausted "reach" "steps")
  refused g "cycle" { lim with states := 1 } (.exhausted "reach" "states")
  refused g "filtered" lim (.scope .constraints)
  -- Only 1 -> 0 breaks rises. Keep the valid tree and both products.
  let .ok back := readB g "back" | throw (IO.userError "back")
  let zero := V.con 0 [.int 0]
  let one := V.con 0 [.int 1]
  requireTest "only the return fails" <|
    back.refined.steps.keeps zero one && !back.refined.steps.keeps one zero &&
    (back.program.edges one).any (·.same zero) && back.program.starts.any (·.same zero) &&
    (StepBehavior.replay back.temporal e.states (StepBehavior.duties back).keys e.products).isNone
  reject g "back" { e with steps := back.refined.steps.setting } .edge
  refused g "back" lim (.violationNeedsRoute "step_properties[0]")
  refused g "unsafe_goal" lim (.violationNeedsRoute "properties[1] at 4, conjunct 0")
  let fair ← checked g "progress"
  reject g "progress" { fair.evidence with fairness := [] } .fairness
  reject g "changed" fair.evidence .product
  refused g "changed" lim (.violationNeedsRoute "properties[0] at 4, conjunct 0")
  -- Unlike always(zero), eventually(n = 1) stays temporal in ordinary Spock.
  let both ← checked g "fair_both"
  reject g "missed" both.evidence .product
  refused g "missed" lim (.violationNeedsRoute "properties[1] at 4, conjunct 0")

-- Direct timings reproduce the old replay predicates. Probe rows and node
-- lookups separately on the same proof. Probe costs overlap the replay.
@[noinline] private def timed (tag : String) (f : Unit → Bool) : IO Unit := do
  let start ← IO.monoMsNow
  unless f () do throw (IO.userError s!"profile {tag}")
  IO.println s!"PROFILE {tag} ms={(← IO.monoMsNow) - start}"

def profile : IO Unit := do
  let start ← IO.monoMsNow
  let g ← fixture "scheduling_allocator.spock"
  IO.println s!"PROFILE read_json_decode_ms={(← IO.monoMsNow) - start} typed_evidence_decode=none"
  let .ok c := readB g "three_clients" | throw (IO.userError "reader")
  let mid ← IO.monoMsNow
  let .ok proposal := propose {} g "three_clients" | throw (IO.userError "proposal")
  IO.println s!"PROFILE search_ms={(← IO.monoMsNow) - mid}"
  let e := proposal.evidence
  let t := e.states
  timed "tree" (fun _ => clean c.program t t)
  timed "raw_edges" (fun _ => t.every (fun v => (legal.steps c.program v).all t.has))
  timed "refinement" (fun _ => opensAll c.fair.whole && t.every (goodR c.fair.whole t))
  for j in c.judged, (_, products) in e.products do
    let .parts parts := products | throw (IO.userError "expected parts")
    let p :: _ := parts | throw (IO.userError "empty parts")
    let h := s!"property={j.at_.index}"
    timed (h ++ " answered") (fun _ => t.every (c.temporal.answered j))
    timed (h ++ " closes") (fun _ => closes c.temporal t p.ways)
    for f in j.form.conjuncts, q in parts, i in [:parts.length] do
      let h := h ++ s!" part={i} arcs={q.arcs.length}"
      let sub := onePart c.temporal j f
      let k := { j with form := f }
      let x := sub.product k
      timed (h ++ " predicates") (fun _ => t.every (sub.answered k))
      timed (h ++ " closes") (fun _ => closes sub t q.ways)
      timed (h ++ " begins") (fun _ => x.begins q.nodes f.plain)
      timed (h ++ " arcs") (fun _ => decide (x.arcs q.nodes = some q.arcs))
      timed (h ++ " empty") (fun _ => Empty.check x.conds q.empty q.arcs)
      let ns := q.nodes.toList
      timed (h ++ " probe_steps") (fun _ => ns.all fun (v, rs) =>
        rs.all fun _ => (legal.steps sub.base v).all t.has)
      timed (h ++ " probe_lookup") (fun _ => ns.all fun (v, rs) =>
        rs.all fun (bs, idx) => q.nodes.number v bs == some idx)
      timed (h ++ " probe_atoms") (fun _ => t.every fun v =>
        f.atoms.all fun a => isOk (k.truth a v))
  IO.println "CHECKPOINT profile"

-- Ordinary Rust row 251 in current/rows.jsonl:751, temporal_inventory.txt:186-188.
def allocator : IO Unit := do
  let g ← fixture "scheduling_allocator.spock"
  let p ← checked g "three_clients"
  let e := p.evidence
  requireTest "251 closed states, source occurrences and expanded fairness"
    (p.states == 1690 && e.fairness.length == 7 && e.products.length == 3)
  let lim : DutyFeed.Limits := {}
  refused g "three_clients" { lim with budget := { lim.budget with bytes := 65536, units := 32768 } }
    (.exhausted "reach" "bytes")
  IO.println "CHECKPOINT 251 and inter-duty exhaustion"


def examples : IO Unit := do
  -- Ordinary Rust baseline rows 184, 113, 256 and 273 respectively.
  for (file, m, states) in [("hour_clock.spock", "live", 12),
      ("ddmin.spock", "ddmin_dual_minimal", 15),
      ("simple_allocator.spock", "three_clients", 400),
      ("sync_termination_detection.spock", "seven", 129)] do
    let p ← checked (← fixture file) m
    requireTest s!"{file} {m} states={states}" (p.states == states)

/-- The real json model has one invariant, no temporal setting. Measure
its v1 tree. Then replay a separate fixture extending just that model
with always(inv), on exactly the same supplied states. No route uses
this test-only source of typed evidence. -/
def ring : IO Unit := do
  let g ← fixture "ewd840.spock"
  let .ok original := readB g "json" | throw (IO.userError "json reader")
  requireTest "json has no temporal properties" original.asks.isEmpty
  let start ← IO.monoMsNow
  let .closed vs := Search.exploreR original.fair.whole 10000
    | throw (IO.userError "json offline fixture")
  let tree := build vs
  let .ok bs := encodeEvidence (.tree tree) | throw (IO.userError "json encode")
  IO.println s!"EWD fixture states={tree.count} bytes={bs.size} prep_ms={(← IO.monoMsNow)-start}"
  requireTest "json real invariant and oversized tree" (tree.count == 1566 && bs.size > 65536 &&
    original.program.starts.all tree.has && clean original.program tree tree)
  let ext ← fixture "timed_json.spock"
  let m := "timed_json"
  let .ok c := readB ext m | throw (IO.userError "extended model")
  let limits : DutyFeed.Limits := {}
  let before ← IO.monoMsNow
  let rows := vs.map (legal.steps c.program)
  let count := rows.foldl (fun n xs => n + xs.length) 0
  let b := { limits.budget with bytes := limits.budget.bytes - bs.size, units := limits.budget.units - bs.size }
  let .ok (.inr (ps, remaining)) := ProductFeed.metered b c vs rows
    | throw (IO.userError "single property product")
  let r := StepBehavior.duties c
  let e : StepBehavior.Evidence := ⟨tree, r.steps, r.lists.model, r.lists.views, ps⟩
  let generated ← IO.monoMsNow
  let .ok _ := DutyCheck.check ext m e | throw (IO.userError "extended fast replay")
  let fast ← IO.monoMsNow
  let .ok _ := StepBehavior.check ext m e | throw (IO.userError "extended old replay")
  let old ← IO.monoMsNow
  IO.println s!"EWD offline one property raw={count} product_debit={b.bytes-remaining.bytes} product_ms={generated-before} new_ms={fast-generated} old_ms={old-fast}"
  requireTest "extended property compared on both checkers" (ps.length == 1 &&
    b.bytes - remaining.bytes > 65536)
  -- Run the bounded public producer separately, without any supplied tree.
  if count > limits.steps then
    refused ext m limits (.exhausted "reach" "steps")
  else
    let _ ← checked ext m
    pure ()

end F0.V11.Compiled.DutyFeed.Controls

open F0.V11.Compiled.DutyFeed.Controls in
def main (args : List String) : IO Unit := do
  if args == ["profile"] then profile
  else
    cycle
    allocator
    examples
    ring
