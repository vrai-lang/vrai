import TraceInput
import CanonicalQuote

/-!
The graphs are real file dumps. The four candidate paths come from ordinary
trace reports, including the proposed last state for each divergence. The
reports do not contain the parsed observations. None of the local mutations
below stands in for those observations.
-/

namespace F0.V11.TraceInput.Controls

set_option Elab.async false
set_option maxRecDepth 65536

def component : Surface.Graph := inputGraph% "component.json"
def forked : Surface.Graph := inputGraph% "forked.json"

-- Quote only the supplied states. The kernel independently replays them.
open Lean in
elab "reported% " path:str : term => do
  let graph ← graphFile "component.json"
  let text ← IO.FS.readFile path.getString
  let decoded : Except String (List V) := do
    let (env, t) ← stateType graph "component_ok"
    let states ← (← Json.parse text).getArr?
    states.toList.mapM (decodeValue env t)
  match decoded with
  | .ok vs => return toExpr vs
  | .error e => throwError "cannot decode reported states: {e}"

def paths : List (List V) :=
  [reported% "hole_ok.json", reported% "hole_bad.json",
   reported% "component_ok.json", reported% "component_bad.json"]

def atColumn (layout : Layout) (name : String) (i : Nat) (seen : Option Int) (s : V) : Bool :=
  (tupleAt layout name s).any (column i seen)

/-- Compare all columns of the *states*, including those the log may hide. -/
def supplied : Bool :=
  match loadLayout component "component_ok" with
  | none => false
  | some (p, layout) =>
    let has := fun (a b : Int) (s : V) =>
      decide (tupleAt layout "n" s = some [.int a, .int b])
    paths.all (candidate p [[has 3 0], [has 3 1]])

theorem supplied_paths : supplied = true := by decide +kernel

/-- Drop only the length test. A legal extra step then escapes through zip. -/
def extraStep : Bool :=
  match loadLayout component "component_ok", paths.head? with
  | some (p, layout), some [a, b] =>
    let rows := [[atColumn layout "n" 0 (some 3)], [atColumn layout "n" 0 (some 3)]]
    let longer := [a, b, a]
    !candidate p rows longer && legal p longer.reverse &&
      (rows.zip longer).all (fun pair => pair.1.all (· pair.2))
  | _, _ => false

theorem reject_extra_step : extraStep = true := by decide +kernel

/-- Removing legality alone admits both a non-start and an impossible stutter. -/
def illegalPaths : Bool :=
  match loadLayout component "component_ok", paths.head? with
  | some (p, layout), some [a, b] =>
    let rows := [[atColumn layout "n" 0 (some 3)], [atColumn layout "n" 0 (some 3)]]
    [[b, a], [a, a]].all fun states =>
      !candidate p rows states && aligned (fun (row : List (V → Bool)) v => row.all (· v)) rows states
  | _, _ => false

theorem reject_illegal : illegalPaths = true := by decide +kernel

/-- On a different source the tuple is the second field and has width three.
Each weak predicate uses the very same inputs as the stronger predicate. -/
def columns : Bool :=
  match loadLayout forked "forked" with
  | some (p, layout) =>
    match p.starts with
    | [s] =>
      match tupleAt layout "lanes" s with
      | some vs =>
        let crossed := fun (i : Nat) (z : Int) =>
          !column i (some z) vs && vs.any (cell (some z))
        let masked := fun (i : Nat) (z : Option Int) =>
          !column i z vs && (z.isNone || column i z vs)
        let sibling := fun (xs : List (Option Int)) =>
          !aligned cell xs vs && (xs.any Option.isNone || aligned cell xs vs)
        let shortRow := fun (xs : List (Option Int)) =>
          !aligned cell xs vs && (xs.zip vs).all (fun pair => cell pair.1 pair.2)
        aligned cell [none, some 6, some 7] vs && column 2 (some 7) vs &&
          crossed 1 7 && masked 3 none && sibling [none, some 9, some 7] &&
          shortRow [some 5, none]
      | none => false
    | _ => false
  | none => false

theorem reject_columns : columns = true := by decide +kernel

/-- Each branch can explain one fact. No branch of this supplied pair can
explain both in the same state. A per-fact choice of path would accept. -/
def splitFacts : Bool :=
  match loadLayout forked "forked" with
  | some (p, layout) =>
    match p.starts with
    | [s] =>
      let runs := (p.edges s).map (fun t => [s, t])
      let facts := [atColumn layout "lanes" 0 (some 8), atColumn layout "lanes" 2 (some 9)]
      runs.length == 2 && runs.all (fun run => legal p run.reverse) &&
        !runs.any (candidate p [[], facts]) &&
        facts.all (fun fact => runs.any (candidate p [[], [fact]]))
    | _ => false
  | none => false

theorem reject_split : splitFacts = true := by decide +kernel

open Lean in
run_cmd do
  for root in [``supplied_paths, ``reject_extra_step, ``reject_illegal, ``reject_columns, ``reject_split] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceInput.Controls
