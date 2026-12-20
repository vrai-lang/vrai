import SemEngine
import SemVerdictControls

/-!
# Effects pilot: the effect fragment on its fixtures

`fixtures/write_read.spock` binds one effect interface, `Log`, to three handlers. Each step
writes a value at one key and reads that key back. `read_back` says the value read is the
value written. The Rust engine reports `mem` ok with 15 states, `tail` ok with 13, and `zero`
failing `State::read_back` on a two-state trace. The independent semantics, with its effect
fragment, agrees on each.

`fixtures/counters_pilot.spock` binds `Counter` once and holds instances that can be told
apart: `left` starts at 10, `right` at 20, each key of `cells` at 0. Shadow fields count what
each instance should hold; the invariants compare them with what an operation returns. Its
`swapped` model binds the two initial instances the other way round, and Rust reports
`State::left_ok` failing after one `bump_left`. `counters_confused.spock` stores the result of
an operation on `left` in `right`, and `counters_crossed.spock` puts the instance taken at one
key back at another. Rust's handle discipline rejects both before checking. The source
semantics has no handle discipline, so it runs them, and each fails an invariant on a reachable
state: the confusion is observable, not only forbidden.

The closures are computed by `explore`, a breadth-first search with fuel, and then checked
by `checkSafe`, which does not trust the search.
-/

namespace SourceSem.EffectControls
open SourceSem SourceSem.Fixtures

/-- Breadth-first exploration with fuel: the states found, in order of discovery. -/
def explore (ctx : Ctx) : Nat → List Val → List Val → List Val
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, v :: todo, seen =>
    let new := (successors ctx v).filter (· ∉ seen)
    explore ctx n (todo ++ new) (seen ++ new)

def closureOf (g : Surface.Graph) (m : String) (fuel : Nat) : List Val :=
  match load g m with
  | .ready ctx starts => explore ctx fuel starts starts
  | _ => []

/-- `Mem` keeps the property, over the 15 states Rust reports. -/
theorem mem_safe : Safe writeRead "mem" ∧ (closureOf writeRead "mem" 64).length = 15 :=
  ⟨checkSafe_sound (S := closureOf writeRead "mem" 64) (by decide +kernel), by decide +kernel⟩

/-- `Tail` keeps it, over the 13 states Rust reports. -/
theorem tail_safe : Safe writeRead "tail" ∧ (closureOf writeRead "tail" 64).length = 13 :=
  ⟨checkSafe_sound (S := closureOf writeRead "tail" 64) (by decide +kernel), by decide +kernel⟩

def node (i : Nat) : Val := .atom "Node" i

def zeroLog (w : Int) : Val := .record "Zero" ["writes"] (.ofList [.int w])

def wr (round got want : Int) (a b : Val) : Val :=
  .record "State" ["round", "got", "want", "logs"]
    (.ofList [.int round, .int got, .int want, .map (.ofList [node 0, node 1]) (.ofList [a, b])])

/-- The trace Rust reports for `zero`: write 1 at `a`, read back 0. -/
def zeroTrace : List Val := [wr 0 0 0 (zeroLog 0) (zeroLog 0), wr 1 0 1 (zeroLog 1) (zeroLog 0)]

/-- `Zero` breaks the property on that trace, and both orders of failure name it. -/
theorem zero_violation :
    checkReported writeRead "zero" zeroTrace (.predicateFalse 0) = true ∧
    checkSafe writeRead "zero" (closureOf writeRead "zero" 64) = false := by
  decide +kernel

/-! ## Counters -/

def cell (n : Int) : Val := .record "Cell" ["n"] (.ofList [.int n])

def nodes (x y : Val) : Val := .map (.ofList [node 0, node 1]) (.ofList [x, y])

def ct (steps lv rv sl sr : Int) (l r : Val) (ca cb : Int) (sc : Int) (sk : Nat) (xa xb : Val) : Val :=
  .record "State" ["steps", "lv", "rv", "seen_l", "seen_r", "left", "right", "cv", "seen_c", "seen_k", "cells"]
    (.ofList [.int steps, .int lv, .int rv, .int sl, .int sr, l, r, nodes (.int ca) (.int cb), .int sc,
      node sk, nodes xa xb])

def ct0 (l r : Val) : Val := ct 0 10 20 10 20 l r 0 0 0 0 (cell 0) (cell 0)

/-- Distinct initial values keep the invariants over the 70 states Rust reports. -/
theorem counters_safe :
    Safe countersPilot "good" ∧ (closureOf countersPilot "good" 256).length = 70 :=
  ⟨checkSafe_sound (S := closureOf countersPilot "good" 256) (by decide +kernel), by decide +kernel⟩

/-- The swapped initialization fails `left_ok` on Rust's trace: `left` starts at 20, so one
`bump_left` returns 21 where 11 is owed. -/
theorem swapped_violation :
    checkReported countersPilot "swapped"
      [ct0 (cell 20) (cell 10), ct 1 11 20 21 20 (cell 21) (cell 10) 0 0 0 0 (cell 0) (cell 0)]
      (.predicateFalse 0) = true := by
  decide +kernel

/-- Wrong path: `left`'s result stored in `right` leaves `left` at 10, so the next
operation on `left` returns 11 again where 12 is owed. -/
theorem confused_violation :
    checkReported countersConfused "confused"
      [ct0 (cell 10) (cell 20), ct 1 11 20 11 20 (cell 10) (cell 11) 0 0 0 0 (cell 0) (cell 0),
       ct 2 12 20 11 20 (cell 10) (cell 11) 0 0 0 0 (cell 0) (cell 0)]
      (.predicateFalse 0) = true := by
  decide +kernel

/-- Crossed key: the instance taken at `a` put back at `b`, so reading `b` returns 1 where
no operation at `b` has run. -/
theorem crossed_violation :
    checkReported countersCrossed "crossed"
      [ct0 (cell 10) (cell 20), ct 1 10 20 10 20 (cell 10) (cell 20) 1 0 1 0 (cell 0) (cell 1),
       ct 1 10 20 10 20 (cell 10) (cell 20) 1 0 1 1 (cell 0) (cell 1)]
      (.predicateFalse 2) = true := by
  decide +kernel

/-! ## Keyed isolation

Over every step of the closure, a key's instance changes only when its own count does: an
operation at one key leaves every other key's instance unchanged. The crossed model breaks
it, so the check discriminates: on the first step of `crossed_violation`, `b`'s instance
changes while its count does not. -/

def cellsOf (v : Val) : Option (List Val) := match v with
  | .record _ names vs => match field "cells" names vs.toList with
    | some (.map _ xs) => some xs.toList | _ => none
  | _ => none

def countsOf (v : Val) : Option (List Val) := match v with
  | .record _ names vs => match field "cv" names vs.toList with
    | some (.map _ xs) => some xs.toList | _ => none
  | _ => none

/-- Every key whose instance changed from `v` to `w` also changed its count. -/
def isolated (v w : Val) : Bool :=
  match cellsOf v, cellsOf w, countsOf v, countsOf w with
  | some c, some c', some n, some n' =>
    c.length = c'.length && (List.zip (List.zip c c') (List.zip n n')).all
      (fun ((x, x'), (m, m')) => x = x' || m != m')
  | _, _, _, _ => false

def isolatedOver (g : Surface.Graph) (m : String) (S : List Val) : Bool :=
  match load g m with
  | .ready ctx _ => S.all fun v => (successors ctx v).all (isolated v)
  | _ => false

theorem keyed_isolation :
    isolatedOver countersPilot "good" (closureOf countersPilot "good" 256) = true ∧
    isolatedOver countersCrossed "crossed" (closureOf countersCrossed "crossed" 256) = false ∧
    isolated (ct0 (cell 10) (cell 20)) (ct 1 10 20 10 20 (cell 10) (cell 20) 1 0 1 0 (cell 0) (cell 1))
      = false := by
  decide +kernel

end SourceSem.EffectControls

#print axioms SourceSem.EffectControls.mem_safe
#print axioms SourceSem.EffectControls.tail_safe
#print axioms SourceSem.EffectControls.zero_violation
#print axioms SourceSem.EffectControls.counters_safe
#print axioms SourceSem.EffectControls.swapped_violation
#print axioms SourceSem.EffectControls.confused_violation
#print axioms SourceSem.EffectControls.crossed_violation
#print axioms SourceSem.EffectControls.keyed_isolation
