import MapInput
import StructuralRecursion
import B0V1Plain

namespace F0029.MapRows
open RustSearch Surface Surface.Check F0029.B0.V1 F0029.Family.Decl
set_option Elab.async false

/-- Propose the reference graph, then check it against the full state
    immediately before the ordinary checker's recursion pass. -/
elab "referenceEdges%" : term => do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  let .ok st := checkModel p.graph p.id.model false | throwError "checker rejected"
  return Lean.toExpr (st.refs.toList.flatMap fun (k,vs) => vs.map (k, ·))

def proposal : List Edge := referenceEdges%
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 280
attribute [local cbv_opaque] String.hash Std.HashMap.toList
theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl
attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

attribute [local cbv_opaque] markRecursion
theorem checked : ordinary pkt.graph pkt.id.model := by
  apply plainB_iff.mp
  conv => cbv
  have finish (s : St) (h : s.refs = proposal.foldl add {}) :
      Check.markRecursion s = .ok ((),s) :=
    mark s (acyclic (k := 16) h (by decide) (by decide) (by kernel_rfl))
  rw [finish _ (by cbv)]
  rfl
end F0029.MapRows
