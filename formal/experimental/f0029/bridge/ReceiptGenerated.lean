import ReceiptPattern
import FamilyInductionEvidence

/- A size-two production run proposes a domain template. Neither this
   run nor the quotation is trusted for success of Tr.accept at any size. -/
namespace F0029.Bridge.Generated
open Machine Pipeline Pipeline.Surface TypedTLA Induction.Run Pattern
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false

deriving instance Lean.ToExpr for Signedness
deriving instance Lean.ToExpr for IntWidth
deriving instance Lean.ToExpr for ArithMode
deriving instance Lean.ToExpr for BvArithOp
deriving instance Lean.ToExpr for BvBitOp
deriving instance Lean.ToExpr for TypedTLA.Expr
deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Fair
deriving instance Lean.ToExpr for IntMode
deriving instance Lean.ToExpr for Cfg
deriving instance Lean.ToExpr for Model

elab "proposeTranslation%" : term => do
  let .ok t := Tr.accept (graphAt 2) request.2 | throwError "production translation refused"
  return Lean.toExpr t.meaning.model

def sample : Model := proposeTranslation%
def source := generalizeModel (emittedModel 2)
def proposal := generalizeModel sample
def candidate := specialize proposal

theorem comparison : Compared source proposal := by
  constructor <;> kernel_rfl

theorem correspondence (n : Nat) (pos : 0 < n) :
    Family.OutcomesAgree (candidate n) (instanceAtSize n pos).source := by
  have eq := (structuralEverySize n pos).2.agreement.identity
  apply compared (n := n) comparison
  · rw [← eq]; kernel_rfl
  · rw [← eq]; kernel_rfl
  · rw [← eq]; kernel_rfl
  · kernel_rfl
  · kernel_rfl

def Realized (n : Nat) : Prop :=
  ∃ t, Tr.accept (graphAt n) request.2 = .ok t ∧ t.meaning.model = candidate n

theorem production (n : Nat) (pos : 0 < n) (h : Realized n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) request.2 := by
  obtain ⟨t,ok,eq⟩ := h
  exact Family.frontend_safe (Tr.tr_meaning_of_accept ok)
    (eq.symm ▸ correspondence n pos) (structuralEverySize n pos).2.result.source

#print axioms comparison
#print axioms correspondence
#print axioms production
run_cmd Induction.audit ``comparison
run_cmd Induction.audit ``correspondence
run_cmd Induction.audit ``production
end F0029.Bridge.Generated
