import EmptyInitProof
import GradeStatementV11

/-! The only inputs to these comparisons are the checked subject and the raw proof. -/
namespace EmptyInitControls
open GradeStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def matchAt (pos : Nat) : Grade :=
  ⟨pos, ⟨.emptyInit, none⟩, ⟨.emptyInit, none⟩, none, none, true⟩

def mismatch : Grade :=
  ⟨2, ⟨.emptyInit, none⟩, ⟨.ok, none⟩, none, none, false⟩

theorem inheritedGrade : Claim subject "empty" [("expect", 2)] [] .emptyInit (matchAt 2) :=
  certify (Raw.emptyInit inherited) kernel_rfl%

theorem shiftedGrade : Claim subject "shifted" [("expect", 3)] [] .emptyInit (matchAt 3) :=
  certify (Raw.emptyInit shifted) kernel_rfl%

theorem filteredGrade : Claim subject "filtered_zero" [("expect", 2)] [("constraints", 3)]
    .emptyInit (matchAt 2) :=
  certify (Raw.emptyInit filtered) kernel_rfl%

theorem successGrade : Claim subject "admitted" [("expect", 2)] [] .ok mismatch :=
  certify (Raw.source success) kernel_rfl%

-- An alias is not a direct dependency on the designated initializer proof.
theorem wrappedGrade : Claim subject "empty" [("expect", 2)] [] .emptyInit (matchAt 2) :=
  inheritedGrade

-- The stateless control really is a loadable assumptions-only request.
example : (F0.V11.readA statelessGraph "expects_ok").toOption.isSome = true := kernel_rfl%
example : Raw subject "want_ok" [("expect", 2)] [] .emptyInit := .emptyInit wantsOk
example : Raw subject "want_invariant" [("expect", 2)] [] .emptyInit := .emptyInit wantsInvariant
example : compareTest subject "want_ok" [("expect", 2)] .emptyInit = none := kernel_rfl%
example : compareTest subject "want_invariant" [("expect", 2)] .emptyInit = none := kernel_rfl%
example : compareTest subject "empty" [("expect", 3)] .emptyInit = none := kernel_rfl%
example : compareTest subject "shifted" [("expect", 2)] .emptyInit = none := kernel_rfl%
example : compareTest subject "empty" [("expect", 2)] .error = none := kernel_rfl%
example : compareTest subject "with_property" [("expect", 2), ("properties", 3)]
    .emptyInit = none := kernel_rfl%
example : compareTest subject "with_fairness" [("expect", 2), ("fairness", 3)]
    .emptyInit = none := kernel_rfl%
example : compareTest subject "with_view" [("expect", 2), ("view", 3)]
    .emptyInit = none := kernel_rfl%

end EmptyInitControls
