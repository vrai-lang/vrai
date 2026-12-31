import BranchMany
import CheckFamilyBytes
import BoundedReach
import V11BranchSearch
import Surface.Json

import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.BranchMany
open Surface (Graph)
set_option Elab.async false

open Lean in
run_cmd do
  for root in [``replay_sound, ``check_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

/-- Untrusted producer. Run the existing bounded frontier once. Retain
one rank certificate per source occurrence even for identical formulas. -/
def propose (g : Graph) (m : String) (lim : ReachLimits) : Except String Evidence := do
  let .ok c := readW g m | throw "reader"
  let old := c.older.older
  let .concrete (.closed t vs _) ← (BoundedReach.walk old.refined lim).mapError (reprStr ·)
    | throw "no closed safe cover"
  return ⟨t, c.judged.map fun j => (j.at_, Search.marksOf c.base j.reads vs j.form)⟩

def limits : ReachLimits := ⟨256, 4096, 4096, 100000, 1000000, 1000000⟩

def solve (g : Graph) (m : String) : Except String (Result × Evidence) := do
  let e ← propose g m limits
  let r ← (check g m 100000 e).mapError (reprStr ·)
  return (r, e)

def fixture (file : String) : IO Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def requireTest (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {name}")
  IO.println s!"PASS {name}"

def original (g : Graph) (m : String) (pos count : Nat) (names : List String)
    (steps : Option Listing) (size : Nat) : IO Evidence := do
  let .error why := Family.deriveRoute g m | throw (IO.userError "unexpected v3 acceptance")
  requireTest s!"v3 {m} refused {why}"
    (if steps.isSome then why == "omissions " ++ reprStr [("step_properties", 3), ("properties", 4)]
     else why == "property count")
  let .ok c := readW g m | throw (IO.userError s!"readW {m}")
  let old := c.older.older
  let s := old.refined.steps
  let keys := c.judged.map (·.at_)
  let expected : List Occurrence := (List.range count).map (⟨pos, ·⟩)
  let (plan, _) ← IO.ofExcept (prepare g m)
  let some label := (plan.view.metadata.excluded.map Family.labelOf).find? (·.key == "properties")
    | throw (IO.userError "no listing")
  IO.println s!"{m} asked={old.standings.map (Search.occurrenceText ·.1)} branch={keys.map Search.occurrenceText} steps={repr (s.setting.map (fun l => (l.position, l.names)))}"
  requireTest "all slots from readW" (decide (keys = expected ∧ keys = old.standings.map Prod.fst ∧ s.setting = steps) &&
    label.methods == names && c.base.deadlock == steps.isSome && c.base.terminal.isSome == steps.isSome)

  let (r, e) ← IO.ofExcept (solve g m)
  requireTest s!"{m} cover {size}" (e.tree.count == size)
  for (k, x) in e.marks do
    let .refused .unsupported := checkBranch g m 100000 k e.tree x .holds
      | throw (IO.userError "unexpected single checker result")
    IO.println s!"PASS original checker refused {Search.occurrenceText k} unsupported"
  requireTest s!"{m} Full holds {names}" (decide (r.steps = steps ∧ r.keys = expected ∧
    r.asked.map Prod.fst = expected ∧ r.requests = []))
  return e

def refuse (g : Graph) (m label : String) (e : Evidence) (want : Refusal) (limit : Nat := 100000) : IO Unit := do
  let .error why := check g m limit e | throw (IO.userError s!"accepted {label}")
  requireTest s!"{label} expected={repr want} actual={repr why}" (decide (want = why))

def recovery : IO Unit := do
  let g ← fixture "recovery_choices.spock"
  let m := "recoverable"
  let e ← original g m 3 2 ["State::both_exits", "State::can_settle_in_one"] none 4
  let [a, b] := e.marks | throw (IO.userError "two occurrences expected")
  refuse g m "missing second" { e with marks := [a] } .missing
  refuse g m "duplicate first" { e with marks := [a, a] } .order
  refuse g m "extra copy" { e with marks := [a, b, b] } .extra
  refuse g m "swapped slots" { e with marks := [b, a] } .order
  refuse g m "swapped certificates" { e with marks := [(a.1, b.2), (b.1, a.2)] } .marks
  let .ranked (.node l v n r) sub := b.2 | throw (IO.userError "no rank to change")
  let corrupt := Marks.ranked (.node l v (n+1) r) sub
  refuse g m "wrong distance" { e with marks := [a, (b.1, corrupt)] } .marks
  refuse g m "start absent" { e with tree := .leaf } .starts
  refuse g m "node limit" e .limit (e.tree.count + markSize a.2 + markSize b.2 - 1)
  let .error why := propose g m { limits with states := 3 } | throw (IO.userError "state limit ignored")
  requireTest "incomplete frontier refused" (why == reprStr ReachStop.states)
  let late ← fixture "deadline.spock"
  refuse late m "second property false with valid ranks" e .notAllStarts
  let broken ← fixture "return.spock"
  let .ok c := readW broken m | throw (IO.userError "return reader")
  let s := c.older.older.refined.steps
  requireTest "only a return to a start breaks a step"
    (!e.tree.every s.heldAt && e.tree.every fun u =>
      (c.base.edges u).all fun w => s.keeps u w || c.base.starts.any (·.same w))
  refuse broken m "broken return" e .step

def snapshot : IO Unit := do
  let g ← fixture "snapshot_order.spock"
  let m := "both_orders_reachable"
  let e ← original g m 4 1 ["State::both_orders"] (some ⟨3, ["held_stays_put"]⟩) 5
  let [(k, .two a _)] := e.marks | throw (IO.userError "expected conjunction")
  refuse g m "missing right conjunct" { e with marks := [(k, a)] } .marks

end F0.V11.Compiled.BranchMany

open F0.V11.Compiled.BranchMany in
def main : IO Unit := do
  recovery
  snapshot
