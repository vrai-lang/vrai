import Data

/-!
Replay the ranking of `arrives` against fresh sources and corrupted evidence.
The check of the arcs alone has to fail, even if every state still has a fair future.
-/

namespace Job
open F0.V11 F0.V11.FairRank
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def passes (ctx : FairContext) (p : Evidence) : Bool :=
  match ctx.judged, p.ranks with
  | [f], [r] => t.every (checks ctx f r)
  | _, _ => false

example : passes c evidence = true := kernel_rfl%

-- Losing the strongly fair helper makes the cycle 0, 1 possible.
example : passes (fair% "graph.json" "cycle") evidence = false := kernel_rfl%
-- Stuttering forever at the start is possible with no model fairness.
example : passes (fair% "graph.json" "idle") evidence = false := kernel_rfl%
-- An action enabled only intermittently can still be owed.
example : passes (fair% "graph.json" "strong_goal") evidence = false := kernel_rfl%

noncomputable def broken : Evidence :=
  { evidence with ranks := evidence.ranks.map fun r => { r with rules := [.done] } }

example : passes c broken = false := kernel_rfl%
-- In particular the implicit self step must respect the ranking.
example : (match c.judged, broken.ranks, c.program.starts with
    | [f], [r], [v] => f.goals.fairness.clauses.all fun k => !(allows c f r k 0 v v)
    | _, _, _ => false) = true := kernel_rfl%

-- Neither a good ranking with no continuations nor an unfair stutter suffices.
example : t.every (accepts c { evidence with ways := .leaf } t) = false := kernel_rfl%
example : c.program.starts.any (fun v => c.temporal.fairly ⟨[], v, []⟩) = false := kernel_rfl%
example : t.every ((fair% "graph.json" "trapped").temporal.goesOn evidence.ways) = false := kernel_rfl%

example : opensAll (fair% "graph.json" "wrong_start").whole = false := kernel_rfl%
example : t.every (goodR (fair% "graph.json" "wrong_step").whole t) = false := kernel_rfl%
example : (fair% "graph.json" "constrained").judged.isEmpty = true := kernel_rfl%

end Job
