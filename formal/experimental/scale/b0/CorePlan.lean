import Attach

/- Propose the complete core values once. A checked equality ties the
   sorted list and the model to the original executable in every proof. -/
namespace F0029.Indexed.Sample
open Pipeline RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

deriving instance Lean.ToExpr for TypedTLA.ArithMode
deriving instance Lean.ToExpr for TypedTLA.BvArithOp
deriving instance Lean.ToExpr for TypedTLA.BvBitOp
deriving instance Lean.ToExpr for TypedTLA.Expr
deriving instance Lean.ToExpr for TypedTLA.Action
deriving instance Lean.ToExpr for TypedTLA.IntMode
deriving instance Lean.ToExpr for TypedTLA.Cfg
deriving instance Lean.ToExpr for Pipeline.Fair
deriving instance Lean.ToExpr for Pipeline.Model

elab "corePlan%" : term => do
  let p := Kernel.capture.1
  let some c := Machine.produce p.graph p.id.model | throwError "core unavailable"
  let rows := ordered (coreRows p.program (Kernel.rawRows p.answer))
  return Lean.toExpr (c.model, rows)

noncomputable def planCore : Model × List TypedTLA.Val := corePlan%
noncomputable def table : VTree := Tree.ofList planCore.2
noncomputable def data := ordered (coreRows packet.program d.rows)

theorem exactTree : (Tree.ofList planCore.2).toList = planCore.2 := by decide +kernel
theorem globalCheck : checkGlobal planCore.1 table = true := by decide +kernel

#print axioms exactTree
#print axioms globalCheck
end F0029.Indexed.Sample
