import SemEngine
import SemVerdictControls

/-!
# Effects pilot: the effect fragment on its fixtures

`fixtures/write_read.spock` binds one effect interface, `Log`, to three handlers. Each step
writes a value at one key and reads that key back. `read_back` says the value read is the
value written. The Rust engine reports `mem` ok with 15 states, `tail` ok with 13, and `zero`
failing `State::read_back` on a two-state trace. The independent semantics, with its effect
fragment, agrees on each.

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

end SourceSem.EffectControls

#print axioms SourceSem.EffectControls.mem_safe
#print axioms SourceSem.EffectControls.tail_safe
#print axioms SourceSem.EffectControls.zero_violation
