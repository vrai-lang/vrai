import CanonicalInduction
import V11Cert
import TupleSymbolic

/-! Derived instances shared by every job. The defaults give `Pilot.context`
    a total definition. The quotations turn an untrusted plan into a literal. -/
open Lean TupleProof

instance : Inhabited Surface.TypeExpr := ⟨.mk (.tuple []) default⟩
instance : Inhabited Surface.Expr := ⟨.mk .hole default⟩
instance : Inhabited Surface.Block := ⟨.mk [] default default⟩
deriving instance Inhabited for Surface.FnItem, Surface.StructItem, Surface.Graph
deriving instance Inhabited for Scope.DeadlockPolicy
deriving instance Inhabited for Frontend.Metadata
deriving instance Inhabited for Frontend.SafetyProjection
deriving instance Inhabited for F0.Loading.Plan
deriving instance Inhabited for SourceSem.Frame
deriving instance Inhabited for SourceSem.Ctx
deriving instance Inhabited for F0.Canonical.Context

deriving instance ToExpr for Kind
deriving instance ToExpr for Layout
deriving instance ToExpr for Operand
deriving instance ToExpr for Guard
deriving instance ToExpr for Write
deriving instance ToExpr for Update
deriving instance ToExpr for Batch
deriving instance ToExpr for Rule
deriving instance ToExpr for Actions
deriving instance ToExpr for Test
deriving instance ToExpr for Program

deriving instance ToExpr for Dispatch.Scalar
deriving instance ToExpr for Dispatch.Column
deriving instance ToExpr for Dispatch.Plan

deriving instance ToExpr for FiniteMap.Shape
deriving instance ToExpr for FiniteMap.Ban
deriving instance ToExpr for FiniteMap.Filter
deriving instance ToExpr for FiniteMap.Local
deriving instance ToExpr for FiniteMap.Arm
deriving instance ToExpr for FiniteMap.Call
deriving instance ToExpr for FiniteMap.Plan
