"""Check the cuts of an already measured assumption without sleeping or timing the run."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def assumption_calls(exercise: Exercise) -> None:
    import check

    job = exercise.home / "assumption-calls"
    job.mkdir()
    (job / "Calls.lean").write_text("""
import V11AssumeHint
open F0.V11 F0.V11.Search.Pieces
#eval show IO Unit from do
  let one := Core.lit (.int 1)
  let eq := Core.op .eq [one, one]
  let tooLarge := Core.op .subsets [.lit (.list ((List.range 55).map (fun i => .int (Int.ofNat i))))]
  let s : Setting := ⟨⟨[.call 1 [], .call 2 [], eq, one, .match_ tooLarge [], eq], [], []⟩⟩
  let call := fun f args n measured => (s.go n [] (.call f args) none measured).run #[]
  -- No operands in the chain. Split the body into two leaves even
  -- though the comparison itself is small.
  let (plan, times) ← call 0 [] 12 true
  let .onward [] (some (.onward [] (some (.onward [] (some (.operands (some (.bool true)) [_, _])))))) := plan
    | throw (.userError "lost nullary cut")
  unless times.size == 2 do throw (.userError "remeasured a nullary call")
  let (.onward [] (some (.leaf _ (some (.int 1)))), _) ← call 3 [] 12 true
    | throw (.userError "lost indivisible body")
  -- With an operand, a measured call says nothing about the cost of its body.
  let (.onward [_] (some (.leaf _ (some (.bool true)))), _) ← call 5 [one] 12 true
    | throw (.userError "inherited operand cost")
  for measured in [false, true] do
    for (f, fuel, why) in [(4, 12, "set budget"), (0, 1, "fuel")] do
      let .error err ← (call f [] fuel measured).toBaseIO | throw (.userError s!"ignored {why}")
      unless err.toString == why do throw err
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Calls")
