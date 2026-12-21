/-! A legacy stand-in for the derived-instance controls, audited as a legacy
prefix of its own (Lean resolves `Pipeline` in the first Lean path entry
that has it, so it cannot sit beside the legacy build). Fieldless
enumerations of two and four constructors with derived instances, as
`Fragment.DualTail.Kind` and `Whole.Records.Temporal.Role` have at
cd26ecc94, and a hand-written function on one. -/
namespace LegacyFix.Derived

inductive Kind where
  | num
  | flag
  deriving DecidableEq

inductive Role | action | formula | state | step
  deriving BEq

def Role.rank (r : Role) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

end LegacyFix.Derived
