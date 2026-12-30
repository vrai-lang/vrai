import FairDeadlineCert
import V11PastQuote
import V11FairRefineQuote

/-! Quote supplied data only. No reader or source binding. The tree, ways,
deadline, loop and miss already have instances in the imported modules. -/

namespace FairDeadlineStatementV11
deriving instance Lean.ToExpr for Input
end FairDeadlineStatementV11

namespace FairDeadlineCert
deriving instance Lean.ToExpr for Result
end FairDeadlineCert
