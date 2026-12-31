import PastCheck
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.PastMemo.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Evidence, ``Reason, ``result, ``atomReason, ``rejection, ``replay, ``replay_sound,
      ``evidenceSize, ``Decision, ``single, ``checkPast, ``checkPast_sound, ``checkPast_exclusive] do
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

def context (g : Surface.Graph) (m : String) : IO PastContext := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let .ok c := readP g m | throw (IO.userError s!"readP failed for {m}")
  return c

def v (n : Int) : V := .con 0 [.int n]

def states : List Int → Tree
  | [] => .leaf
  | n :: ns => .node .leaf (v n) (states ns)

def rows {α} : List (Int × α) → Map α
  | [] => .leaf
  | (n, a) :: rest => .node .leaf (v n) a (rows rest)

def normal : Loop V := ⟨[v 0, v 1], v 2, []⟩
def bypass : Loop V := ⟨[v 0, v 3], v 2, []⟩
def slot : Occurrence := ⟨2, 0⟩

def probe (label : String) (expected actual : Bool) : IO Unit := do
  let detail := s!"{label} expected={expected} actual={actual}"
  unless actual == expected do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

/-- Mutant: the start is checked but any nonempty bucket will do at a successor. -/
def stateOnly (p : Program) (j : JudgedP) (f : Past Nat) (hs : Histories) : Bool :=
  (p.starts.all fun w => hs.has w (f.first (j.reads · w))) &&
  hs.toList.all fun (w, ms) => ms.all (·.now) && (w :: legal.steps p w).all fun u =>
    (hs.find u).any fun xs => !xs.isEmpty

def checkpoint (g : Surface.Graph) : IO (Evidence × Evidence) := do
  let good ← context g "seen_before_ok"
  let bad ← context g "seen_before_bad"
  let some a := good.at_ slot | throw (IO.userError "good occurrence")
  let some b := bad.at_ slot | throw (IO.userError "bad occurrence")
  let .always f := a.form | throw (IO.userError "good past")
  let .always h := b.form | throw (IO.userError "bad past")
  let yes := f.memo a.reads normal.run
  let no := h.memo b.reads bypass.run
  let honest := rows [(0, [yes 0]), (1, [yes 1]), (2, [yes 2])]
  let forged := rows [(0, [no 0]), (2, [yes 2]), (3, [no 1])]
  let proof := Evidence.tree (states [0,1,2]) (.past honest)
  let fake := Evidence.tree (states [0,2,3]) (.past forged)
  probe "same state, opposite history" true
    ((normal.run 2).same (bypass.run 2) && (yes 2).now && !(no 2).now)
  probe "seen_before_ok 012 kept" true (replay good slot proof).isNone
  probe "seen_before_ok 012 broken" false (brokenP good slot normal ⟨2,0⟩)
  probe "seen_before_bad 032 broken" true (brokenP bad slot bypass ⟨2,0⟩)
  probe "seen_before_bad 012 substituted path" false (brokenP bad slot normal ⟨2,0⟩)
  probe "seen_before_bad substituted memo, state-only mutant" true (stateOnly bad.base b h forged)
  probe "seen_before_bad substituted memo, product" false
    (provesP bad slot (states [0,2,3]) (.past forged))
  probe "seen_before_bad rejected at history" true (decide (replay bad slot fake = some .history))
  return (proof, fake)

inductive Observed where
  | holds (kind : Kind)
  | refuted (kind : Kind)
  | refused (why : Reason)
  | malformed
  deriving DecidableEq, Repr

/-- Check both the occurrence and the exact lasso returned to the caller. -/
def observe (requested : Occurrence) (e : Evidence) : Decision → Observed
  | .refused why => .refused why
  | .accepted k (.unsupported _) kind out =>
    if k = requested then
      match e, out with
      | .tree .., .holds [] [u] => if u = k then .holds kind else .malformed
      | .loop l _, .refuted u w => if u = k ∧ w = l then .refuted kind else .malformed
      | _, _ => .malformed
    else .malformed
  | _ => .malformed

def expect (g : Surface.Graph) (m label : String) (e : Evidence) (want : Observed)
    (echo : Occurrence := slot) (limit : Nat := 64) : IO Unit := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let got := observe echo e (checkPast g m limit echo e)
  let detail := s!"{g.entry}::{m} {label} expected={repr want} actual={repr got}"
  unless got = want do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def pastCases (g : Surface.Graph) (proof fake : Evidence) : IO Unit := do
  let yes := "seen_before_ok"
  let no := "seen_before_bad"
  let miss := Evidence.loop bypass ⟨2,0⟩
  expect g yes "012" proof (.holds .past)
  expect g no "032" miss (.refuted .past)
  expect g no "same terminal state, wrong memo" fake (.refused .history)
  expect g no "wrong path" (.loop normal ⟨2,0⟩) (.refused .edge)
  expect g no "moved slot" miss (.refused .occurrence) ⟨1,0⟩
  expect g yes "moved index" proof (.refused .occurrence) ⟨2,1⟩
  expect g no "repeated state" (.loop ⟨[v 0,v 3,v 3], v 2, []⟩ ⟨3,0⟩) (.refuted .past)
  expect g no "only closing edge 2 to 3 illegal" (.loop ⟨[v 0], v 3, [v 2]⟩ ⟨2,0⟩) (.refused .edge)
  expect g no "before failure" (.loop bypass ⟨1,0⟩) (.refused .noMiss)
  expect g yes "positive limit reached" proof (.refused .limit) slot 9
  expect g no "negative limit reached" miss (.refused .limit) slot 5
  expect g no "excessive offset" (.loop bypass ⟨1000000,0⟩) (.refused .limit)
  let .tree _ x := proof | throw (IO.userError "expected tree")
  expect g yes "no start" (.tree .leaf x) (.refused .starts)
  expect g yes "no successor" (.tree (states [0,1]) x) (.refused .closure)
  expect g "on_time_ok" "wrong evidence kind" proof (.refused .wrongKind)
  expect g yes "no history" (.tree (states [0,1,2]) (.past .leaf)) (.refused .history)
  expect g "normal" "no goal" proof (.refused .unsupported)

def due (n : Nat) (rs : List (Int × Nat)) : Evidence :=
  .tree (states [0,1,2]) (.due ⟨n, rows rs⟩)

def deadlineCases (g : Surface.Graph) : IO Unit := do
  let yes := "on_time_ok"
  let no := "on_time_bad"
  let ranks : List (Int × Nat) := [(0,1), (1,0)]
  expect g yes "one change" (due 1 ranks) (.holds (.within 1))
  expect g yes "wrong bound" (due 2 ranks) (.refused .deadline)
  expect g yes "missing rank" (due 1 [(0,1)]) (.refused .deadline)
  expect g yes "nondecreasing rank" (due 1 [(0,1), (1,1)]) (.refused .deadline)
  expect g no "two changes" (.loop bypass ⟨0,2⟩) (.refuted (.within 1))
  expect g no "too short" (.loop bypass ⟨0,1⟩) (.refused .noMiss)
  expect g no "parked before enabled change" (.loop ⟨[v 0], v 3, []⟩ ⟨0,1⟩) (.refused .continuation)
  expect g no "miss budget" (.loop bypass ⟨0,1000000⟩) (.refused .limit)

/-- Mutate only the last disjunction of the deadline check. One variant drops
the cycle arm. The other reaches the cycle but never inspects its states. -/
def cycleCases (g : Surface.Graph) (goalOnCycle : Bool) : IO Unit := do
  let m := "on_time_bad"
  let c ← context g m
  let some j := c.at_ slot | throw (IO.userError "missing deadline")
  let .within k p q := j.form | throw (IO.userError "wrong formula")
  let l := bypass
  let x : Miss := ⟨0,2⟩
  let absent := fun w => !q.now (j.reads · w)
  let before := p.still && q.still && goesOn c.base l && p.now (j.reads · (l.run x.at_)) &&
    (List.range x.far).all fun i => absent (l.run (x.at_ + i))
  let n := changed l.run x.at_ x.far
  let late := Nat.blt k n
  let parked := Nat.ble l.stem.length (x.at_ + x.far)
  probe "prefix valid, exactly two changes at bound two" true (before && n == 2 && k == 2 && parked)
  probe "cycle goal absent" (!goalOnCycle) (l.cycle.all absent)
  probe "omitted cycle arm" false (before && late)
  probe "unchecked cycle contents" true (before && (late || parked))
  probe "existing brokenP with cycle" (!goalOnCycle) (brokenP c slot l x)
  expect g m "only the cycle can decide" (.loop l x)
    (if goalOnCycle then .refused .noMiss else .refuted (.within 2))

def extraCases (g : Surface.Graph) (proof : Evidence) : IO Unit := do
  expect g "fair_case" "fairness" proof (.refused .fairness)
  expect g "two_cases" "second obligation" proof (.refused .unsupported)
  expect g "moved_case" "old occurrence" proof (.refused .occurrence)
  expect g "moved_case" "actual occurrence" proof (.holds .past) ⟨3,0⟩
  expect g "open_case" "omitted expect" proof (.refused .description)
  expect g "fault_case" "atom divides by zero" proof (.refused .atomFault)
  expect g "gap_case" "atom exceeds set budget" proof (.refused .atomGap)
  expect g "fault_case" "fault on loop" (.loop normal ⟨2,0⟩) (.refused .atomFault)
  expect g "gap_case" "gap on loop" (.loop normal ⟨2,0⟩) (.refused .atomGap)
  -- Both histories now occur on one graph under the very same model.
  let m := "fork_case"
  let c ← context g m
  let some j := c.at_ slot | throw (IO.userError "fork occurrence")
  let .always f := j.form | throw (IO.userError "fork past")
  let yes := f.memo j.reads normal.run
  let no := f.memo j.reads bypass.run
  let merged := rows [(0,[yes 0]), (1,[yes 1]), (2,[yes 2]), (3,[no 1])]
  probe "fork merged, state-only mutant" true (stateOnly c.base j f merged)
  expect g m "merged at 2" (.tree (states [0,1,2,3]) (.past merged)) (.refused .history)
  expect g m "012 has no miss" (.loop normal ⟨2,0⟩) (.refused .noMiss)
  expect g m "032 has a miss" (.loop bypass ⟨2,0⟩) (.refuted .past)

end F0.V11.Compiled.PastMemo.Controls

open F0.V11.Compiled.PastMemo.Controls in
def main : IO Unit := do
  let g ← fixture "history_pairs.spock"
  let (proof, fake) ← checkpoint g
  pastCases g proof fake
  deadlineCases g
  cycleCases (← fixture "within.spock") false
  cycleCases (← fixture "goal.spock") true
  extraCases (← fixture "extra.spock") proof
