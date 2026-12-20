import ReviewedEndpoints

-- Deliberately invalid inputs. Compiled only by audit-test, never packaged.
namespace AuditFixtures
open Pipeline.Surface F0029.Induction.Run

def proofSide : Prop := ElabSafe (Tr.Frontend.tr raw.1) raw.2
theorem disguised : proofSide := checkedExport
-- The previous compatibility check alone accepts this alias.
example : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := disguised

theorem conditional (_ : proofSide) : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := checkedExport
theorem extra (_ : True) : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := checkedExport
elab "reviewedModel%" : term => return Lean.toExpr Portable.policy.model
theorem restricted (n : Nat) (h : 1 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) reviewedModel% :=
  reviewedFamily n (Nat.lt_trans Nat.zero_lt_one h)

axiom planted : True
theorem intermediate : True := planted
theorem hidden : ElabSafe (Tr.Frontend.tr raw.1) raw.2 :=
  And.left (And.intro checkedExport intermediate)

end AuditFixtures
