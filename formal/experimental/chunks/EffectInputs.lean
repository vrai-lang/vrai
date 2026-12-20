import EffectGraphs
import ChunkPlan

/- Both models have four cells, with two stored under the keys of the
   exclusive range 0..2. The declaration order determines the state,
   even for the constructor calls and literal in init_order. -/
namespace SourceSem.Chunks.Effects
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def cell (n : Int) : Val := .record "Cell" ["n"] (.ofList [.int n])

def state (l r x y : Int) (lastKey := (1 : Int)) : Val :=
  .record "State" ["left", "right", "cells"] (.ofList
    [cell l, cell r, .map (.ofList [.int 0, .int lastKey]) (.ofList [cell x, cell y])])

def initial (g : Surface.Graph) : Bool :=
  match load g "m" with
  | .ready ctx [v] =>
    decide (v = state 0 0 0 0) && decide (ctx.frame.slots = .ok [.generated]) &&
      decide (generated ctx.frame v = .ok (some (.verdict .holds))) &&
      decide (diagnose ctx v = .ok none)
  | _ => false

theorem two_start : initial twoCounters = true := by decide +kernel
theorem order_start : initial initOrder = true := by decide +kernel

#print axioms two_start
#print axioms order_start
run_cmd audit ``two_start
run_cmd audit ``order_start
end SourceSem.Chunks.Effects
