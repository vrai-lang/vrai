import B1Work
import SurfaceQuote

namespace B1Feas
open Surface Surface.Check

elab "probeGraph% " id:str : term => do F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def die : Graph := probeGraph% "die_hard"
def chain : Graph := probeGraph% "chain"

def accepted (g : Graph) (name : String) :=
  (checkModel g name false).toOption.isSome

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 240
attribute [local cbv_opaque] String.hash Std.HashMap.toList markRecursion
theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl
theorem intFn (body : Block) : fnBlock body .int = block body (some .int) := rfl
attribute [local cbv_eval] boolFn intFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  callExprAt.eq_def actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

theorem mark (s : St) (h : Clear s.refs) : Check.markRecursion s = .ok ((),s) :=
  worklist s h

-- Split on the concrete insertion keys left by the checker. Each pop
-- uses the same general proof, including the final empty queue.
macro "acceptProbe" : tactic => `(tactic| (
  conv => cbv
  rw [mark _ (by
    dsimp only
    intro a
    simp only [Std.HashMap.getD_insert,Std.HashMap.getD_emptyWithCapacity,beq_iff_eq]
    repeat' first | rfl | (subst a; decide +kernel) | split)]
  rfl))

theorem die_checked : accepted die "die_hard" = true := by acceptProbe
theorem chain_checked : accepted chain "probe" = true := by acceptProbe
#print axioms die_checked
#print axioms chain_checked
end B1Feas
