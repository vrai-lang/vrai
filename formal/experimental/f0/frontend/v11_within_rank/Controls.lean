import Data

namespace Job
open F0.V11 F0.V11.FairRank
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

def blocked := within% "graph.json" "blocked"
def idle := within% "graph.json" "idle"

-- A raw helper can be enabled when every changing step is excluded.
example : blocked.program.starts.any (fun v =>
    (onward blocked.base.steps.context v).isEmpty &&
    blocked.model.fairness.clauses.any (fun k => !(blocked.model.fairness.idle k v))) = true := kernel_rfl%
-- Neither a raw link across the boundary nor a stutter there closes the model.
example : closesQ (WithinRank.confined blocked) t evidence.ways = false := kernel_rfl%
example : blocked.program.starts.any (fun v =>
    (WithinRank.confined blocked).fairly ⟨[], v, []⟩) = false := kernel_rfl%

-- Without a helper, the ranking must reject stuttering at the initial state.
example : idle.program.starts.any (evidence.checksAt (onward idle.base.steps.context) idle) = false :=
  kernel_rfl%

-- Safety still checks the *excluded* raw step and start.
example : t.every (goodR (within% "graph.json" "wrong_exit").whole t) = false := kernel_rfl%
example : opensAll (within% "graph.json" "wrong_start").whole = false := kernel_rfl%

end Job
