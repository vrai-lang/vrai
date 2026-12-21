/-! A legacy stand-in for the derived-instance controls, audited as a legacy
prefix of its own (Lean resolves `Pipeline` in the first Lean path entry
that has it, so it cannot sit beside the legacy build). Fieldless
enumerations of two and four constructors with derived instances, as
`Fragment.DualTail.Kind` and `Whole.Records.Temporal.Role` have at
cd26ecc94, hand-written functions on one, a private one, and one by
`Nat.rec`. -/
namespace LegacyFix.Derived

inductive Kind where
  | num
  | flag
  deriving DecidableEq

inductive Role | action | formula | state | step
  deriving BEq

def Role.rank (r : Role) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

def scale (n : Nat) : Nat := n * 2 + n / 5 + 13

def Role.bump (r : Role) : Nat := scale (r.ctorIdx + 1) + 2 * r.ctorIdx

private def Role.weight (r : Role) : Nat := r.ctorIdx * 5 + r.ctorIdx / 3 + 11

def Role.viaRec (r : Role) : Nat := Nat.rec 3 (fun k acc => acc * 2 + k + 1) r.ctorIdx

/-- The type of a `match` on `Role` with two constructor patterns and a
wildcard, whose value is the wildcard alternative, as
`B0Fix.Derived.Quad.match_88` has. -/
def Role.wild.{u} (motive : Role → Sort u) (x : Role) (_h_1 : Unit → motive .action)
    (_h_2 : Unit → motive .formula) (h_3 : (x : Role) → motive x) : motive x := h_3 x

end LegacyFix.Derived
