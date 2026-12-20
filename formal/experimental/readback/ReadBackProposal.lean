import ReadBackAgreement

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline Pipeline.Surface TypedTLA SourceSem.Fixtures

/- The executable makes two compact proposals from the independently
   pinned graph. Neither is used as evidence of acceptance. -/
elab "effectTable% " role:str : term => do
  let .ok s := Front.run writeRead role.getString | throwError "checker refused"
  return Lean.toExpr s.effects

deriving instance Lean.ToExpr for ArithMode
deriving instance Lean.ToExpr for BvArithOp
deriving instance Lean.ToExpr for BvBitOp
deriving instance Lean.ToExpr for TypedTLA.Expr
deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Fair
deriving instance Lean.ToExpr for IntMode
deriving instance Lean.ToExpr for Cfg
deriving instance Lean.ToExpr for Model

elab "translationCandidate% " role:str : term => do
  let .ok t := Tr.accept writeRead role.getString | throwError "translation refused"
  return Lean.toExpr t.model.M

end F0029.RustSearch.ReadBack.Tests
