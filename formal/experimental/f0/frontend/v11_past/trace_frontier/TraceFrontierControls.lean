import TraceFrontier
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.TraceFrontier.Controls
open TraceInput

set_option Elab.async false
set_option maxRecDepth 65536

-- The Frame fork from TraceInputControls, encoded directly as a typed V11
-- program. Each branch returns to init, so later rows can observe a revisit.
def mkFrame (stamp x y z : Int) : V := .con 0 [.int stamp, .con 0 [.int x, .int y, .int z]]
def start := mkFrame 0 5 6 7
def left := mkFrame 1 8 6 7
def right := mkFrame 1 5 6 9
def layout : Layout := [("stamp", .int), ("lanes", .tuple [.int, .int, .int])]
def atState (v : V) : Core := .op .eq [.var 0, .lit v]
def go (v : V) : Act := .ret (.lit v)

def model (step : Act) : Program :=
  ⟨.full, ⟨[], [step], []⟩, 0, [], .tuple (layout.map Prod.snd), false, false, none, [start]⟩

def fork (a b : V) := model (.ite (atState start) (.arms [go a, go b]) (go start))
def forward := fork left right
def backward := fork right left

def lane (i : Nat) (value : Option Int) (v : V) : Bool :=
  (tupleAt layout "lanes" v).any (column i value)

def initial := lane 1 (some 6)
def nine := lane 2 (some 9)
def eight := lane 0 (some 8)

-- The two deliberately weakened searches use the same complete candidates.
def tryBranches (p : Program) (branches : List V) (row : List (V → Bool)) : Bool :=
  branches.any fun t => candidate p [[initial], row] [start, t]

def firstOnly (p : Program) (row : List (V → Bool)) :=
  tryBranches p ((p.edges start).take 1) row

def perColumn (p : Program) (row : List (V → Bool)) :=
  row.all fun test => tryBranches p (p.edges start) [test]

theorem first_loses_match :
    forward.edges start = [left, right] ∧ firstOnly forward [nine] = false ∧
    tryBranches forward (forward.edges start) [nine] = true ∧
    firstOnly backward [nine] = true := by decide +kernel

theorem columns_invent_match :
    perColumn forward [nine, eight] = true ∧
    tryBranches forward (forward.edges start) [nine, eight] = false := by decide +kernel

def firstRow : Row := [resolvedTest initial]
def secondRow : Row := [resolvedTest nine]
def oneBranch := [firstRow, secondRow]
def impossible := [firstRow, [resolvedTest nine, resolvedTest eight]]

theorem both_orders :
    search forward 3 oneBranch = .found [start, right] ∧
    search backward 3 oneBranch = .found [start, right] ∧
    search forward 3 impossible = .noMatch ∧
    search backward 3 impossible = .noMatch := by decide +kernel

def twoStarts : Program := { forward with starts := [left, right] }

theorem initialization :
    search twoStarts 2 [secondRow] = .found [right] ∧
    search twoStarts 1 [secondRow] = .inconclusive ∧
    search forward 1 [secondRow] = .noMatch ∧
    candidate forward [[nine]] [right] = false := by decide +kernel

-- Column zero is masked. The sibling in column one must still match.
def masked (middle : Int) : Row :=
  [resolvedTest (lane 0 none), resolvedTest (lane 1 (some middle)), resolvedTest nine]

theorem hole_is_local :
    search forward 3 [firstRow, masked 6] = .found [start, right] ∧
    search forward 3 [firstRow, masked 7] = .noMatch ∧
    search forward 3 [firstRow, [resolvedTest (lane 0 none), resolvedTest nine]] =
      .found [start, right] := by decide +kernel

def stay := model (.ite (atState start) (.arms [go left, go right]) (.ret (.var 0)))

-- Both prefixes survive row two. Only the second can satisfy the last
-- observation in stay. In forward both return to the same previously seen
-- state, with their separate predecessor chains intact.
theorem survivors :
    search stay 5 [firstRow, firstRow, secondRow] = .found [start, right, right] ∧
    frontier forward 5 [firstRow, firstRow, firstRow] =
      some [[start, left, start], [start, right, start]] ∧
    search forward 4 [firstRow, secondRow, secondRow] = .noMatch ∧
    search forward 4 [firstRow, secondRow, firstRow] = .found [start, right, start] := by
  decide +kernel

-- A truncating search could discard the last branch before it matches,
-- or declare success before checking the rest of the layer.
theorem last_branch :
    search forward 0 oneBranch = .inconclusive ∧
    search forward 2 oneBranch = .inconclusive ∧
    search backward 2 oneBranch = .inconclusive ∧
    search forward 2 impossible = .inconclusive ∧
    search forward 3 oneBranch = .found [start, right] ∧
    search forward 3 impossible = .noMatch := by decide +kernel

def lastStep (action : Act) :=
  model (.ite (atState start) (.arms [go left, go right]) (.ite (atState right) action (go start)))
def missing := lastStep .unused
def failed := lastStep (.ret (.op .head [.lit (.list [])]))
def inv (body : Core) : Program :=
  { forward with prog := { forward.prog with funcs := [body] }, invariants := [0] }

-- The edge projection alone loses the difference between a gap and a
-- genuinely empty successor set. Inspect even the last visited state.
theorem incomplete_evaluation :
    missing.edges right = [] ∧
    search missing 3 oneBranch = .inconclusive ∧
    search missing 3 [firstRow, [resolvedTest eight]] = .inconclusive ∧
    search failed 3 impossible = .inconclusive ∧
    search (inv (.ite (atState right) (.op .head [.lit (.list [])]) (.lit (.bool true))))
      3 oneBranch = .inconclusive ∧
    search (inv (.ite (atState right) (.lit (.bool false)) (.lit (.bool true))))
      3 oneBranch = .noMatch := by decide +kernel

def stopped := model (.arms [])

theorem no_implicit_stutter :
    stopped.edges start = [] ∧
    search stopped 1 [firstRow] = .found [start] ∧
    search stopped 2 [firstRow, firstRow] = .noMatch ∧
    search {stopped with deadlock := true} 1 [firstRow] = .noMatch := by decide +kernel

-- The caller checks the layout before supplying even a masked column.
def resolvedLane (i : Nat) (value : Option Int) : Option Reader :=
  if i < 3 then
    some fun v => match tupleAt layout "lanes" v with
      | some vs => .ok (column i value vs)
      | none => .fault
  else none

def badRead : Option Reader := some fun _ => .fault
def unknownRead : Option Reader := some fun _ => .gap .fuel

-- Static failures are checked even after an impossible prefix. Dynamic
-- failures must not be short-circuited by a known false sibling.
theorem malformed_or_partial :
    search forward 3 [] = .inconclusive ∧
    search forward 3 [firstRow, []] = .inconclusive ∧
    search {forward with starts := []} 3 oneBranch = .inconclusive ∧
    search forward 3 [firstRow, [resolvedLane 3 none]] = .inconclusive ∧
    search forward 3 [secondRow, [none]] = .inconclusive ∧
    search forward 3 [firstRow, [resolvedTest nine, badRead]] = .inconclusive ∧
    search forward 3 [firstRow, [resolvedTest eight, unknownRead]] = .inconclusive ∧
    search forward 3 [firstRow, [resolvedTest (lane 1 (some 7)), badRead]] = .inconclusive := by
  decide +kernel

open Lean in
run_cmd do
  for root in [``aligned_last, ``live_cons, ``valid_cons, ``expand_mem, ``sweep_exact,
      ``valid_chrono, ``frontier_exact, ``found_sound, ``noMatch_iff, ``noMatch_sound,
      ``found_iff, ``first_loses_match, ``columns_invent_match, ``both_orders, ``initialization,
      ``hole_is_local, ``survivors, ``last_branch, ``incomplete_evaluation,
      ``no_implicit_stutter, ``malformed_or_partial] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceFrontier.Controls
