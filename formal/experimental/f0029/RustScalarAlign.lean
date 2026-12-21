import RustScalarFront
import RustSearchInventory

namespace F0029.RustSearch.Kernel.Scalar
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface Plain
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
set_option cbv.maxSteps 600000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

attribute [local cbv_eval] Tr.trBlockA.eq_def Tr.trA.eq_def Tr.tr.eq_def
  Tr.trFields.eq_def Tr.trDest.eq_def Tr.trAt.eq_def Tr.trPath.eq_def Tr.tyDom.eq_def
  Tr.typeDom.eq_def Tr.binderDom.eq_def Tr.trAny.eq_def Tr.inlineA.eq_def Tr.bindParamsA.eq_def
  Tr.trMethod.eq_def Tr.trBinary.eq_def Tr.Tm.field.eq_def Tr.Tm.tup.eq_def

-- The quotation is a proposal. Check every source span and the entire
-- reference list by definitional equality before using it to reduce align.
deriving instance Lean.ToExpr for Frame.Ref

elab "proposedRefs%" : term => return Lean.toExpr produced.source.frame.header.invs
def references : List Frame.Ref := proposedRefs%

theorem written : produced.source.frame.header.invs = references := by kernel_rfl
theorem policy : produced.model.deadlock = capture.1.program.model.deadlock := by kernel_rfl
theorem count : produced.model.invs.length = capture.1.requests.length := by kernel_rfl
theorem index (i : Nat) : produced.source.index i = 0 + i := by kernel_rfl

-- Keep the checked core opaque during cbv. The four projection lemmas
-- above bind every field read by align, including the zero generated prefix.
attribute [local cbv_opaque] produced

def translation : Option Pipeline.Model := do
  let t ← (Tr.trFull finalState).toOption
  let _ ← (Tr.disciplineOf finalState (SurfaceErase.file chosen.file.ast) capture.1.id.model).toOption
  let _ ← (align capture.1 finalState t admitted produced).toOption
  return t.model.M

theorem ok : translation = some capture.2.1 := by
  unfold translation
  simp only [align,policy,count,index,written]
  conv => lhs; cbv
  kernel_rfl

#print axioms ok
run_cmd Induction.audit ``ok
end F0029.RustSearch.Kernel.Scalar
