import TransitionRows
import EffectFrontiers

namespace SourceSem.Chunks.Rust.Controls
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

/-- Begin with the real successful observation. Remove just the second
    stutter, leaving the first-occurrence list unchanged. Also try changing
    the order, raising a fault beside all the successes, and failing either
    evaluator. No branch may turn an error into an empty or partial list. -/
def discriminates (c : Capture) (g : Surface.Graph) (ys : List Val) : Bool :=
  match SpockIR.Ctx.load c.program, load g "m", c.rows.head?, ys.head? with
  | .ok ir, .ready ctx _, some x, some y =>
    match ir.successors x, step ctx y with
    | .ok us, .done vs false =>
      let check := cleanStep index c.rows ys 6 5
      let short := us.take 2 ++ us.drop 3
      check (.ok us) (.done vs false) &&
      decide (us[0]? = some x ∧ us[2]? = some x) &&
      decide (short = firstIR us) &&
      !check (.ok short) (.done vs false) &&
      !check (.ok us.reverse) (.done vs false) &&
      !check (.ok us) (.done vs true) &&
      !check (.ok us) (.gap .fuel) &&
      !check (.error (.undefined "fault")) (.done vs false) &&
      !check (.error (.limit "limit")) (.done vs false) &&
      !check (.error (.unsupported "unsupported")) (.done vs false)
    | _, _ => false
  | _, _, _, _ => false

theorem two_refusals : discriminates two twoCounters twoRows = true := by decide +kernel

#print axioms two_refusals
run_cmd audit ``two_refusals
end SourceSem.Chunks.Rust.Controls
