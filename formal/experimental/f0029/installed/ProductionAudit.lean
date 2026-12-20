import ReceiptRealized
import StatementAudit

/- Public statements independent of the generator. Only raw is spliced.
   A reference pins the syntax and the ledger pins the definition closure. -/
namespace F0029.Installed
open Lean StatementAudit Induction.Run Pipeline.Surface
set_option maxHeartbeats 64000000
set_option maxRecDepth 32768
set_option Elab.async false

def familyReference : Prop :=
  ∀ (n : Nat), 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) request.2

def anchorReference : Prop :=
  ElabSafe (Tr.Frontend.tr raw.1) raw.2

-- The full Frontend includes IR placement (partial retype). Neither
-- endpoint consults it. Check the projection by definitional equality.
theorem safetyProjection (g : _root_.Surface.Graph) (m : String) :
    ElabSafe (Tr.Frontend.tr g) m =
    (∃ r, ((·.meaning) <$> Tr.accept g m) = .ok r ∧
      r.model.plain = true ∧ Pipeline.Safe r.model) := rfl

def family := ``Bridge.Generated.everyPositive
def anchor := ``Bridge.Generated.originalVerdict

def policy : Allowlist where
  entries := [``ElabSafe, ``Tr.Frontend.tr, ``Machine.produce, ``Driver.views,
    ``Driver.Views.strengthened, ``Machine.Checked.source, ``Machine.Source.frame,
    ``Frame.Domain.span, ``Frame.Header.atomSpan]
  modules := [
    `Callable, `DriverInput, `Frame, `ModelBlocks, `ModelCheck, `ModelDeclarations,
    `ModelEvidence, `ModelInputs, `ModelLink, `ModelPiece, `ModelResolve, `ModelScalar,
    `ModelSource, `Pipeline.FreeVars, `Pipeline.Fx, `Pipeline.FxLink, `Pipeline.FxModel,
    `Pipeline.FxTyping, `Pipeline.IR.RefineSymVerify, `Pipeline.Model,
    `Pipeline.Surface.Ast, `Pipeline.Surface.Diff, `Pipeline.Surface.Entries,
    `Pipeline.Surface.Erase, `Pipeline.Surface.Front, `Pipeline.Surface.Handles,
    `Pipeline.Surface.Hoist, `Pipeline.Surface.Limits, `Pipeline.Surface.Meaning,
    `Pipeline.Surface.Tr.Accept, `Pipeline.Surface.Tr.Base, `Pipeline.Surface.Tr.Cx,
    `Pipeline.Surface.Tr.Expr, `Pipeline.Surface.Tr.Full, `Pipeline.Surface.Tr.Fx,
    `Pipeline.Surface.Tr.FxRefine, `Pipeline.Surface.Tr.IRDiff, `Pipeline.Surface.Tr.Model,
    `Pipeline.Surface.Tr.Pattern, `Pipeline.Surface.Tr.Props, `Pipeline.Surface.Tr.Reading,
    `Pipeline.Surface.Tr.Refine, `Pipeline.Surface.Tr.Sym, `Pipeline.Surface.Verify,
    `Pipeline.SymModel, `Pipeline.Temp, `Pipeline.Typing, `Producer, `Provider, `Raw,
    `Source, `Specialization, `Surface.Check.Base, `Surface.Check.Expr,
    `Surface.Check.Model, `Surface.Effects, `Surface.Pure, `Surface.Syntax,
    `TypedTLA.Actions, `TypedTLA.Eval, `TypedTLA.Inductive, `TypedTLA.Mode,
    `TypedTLA.Order, `TypedTLA.Syntax, `TypedTLA.TypingM]

def ledger : List Entry := [
  ⟨family, .statement, "⊢", "12fb717c30286431", .semantic "resized production safety"⟩,
  ⟨family, .hypothesis, "#0 data Nat", "398ae59fa7181a19", .domain "carrier size"⟩,
  ⟨family, .hypothesis, "#1 prop LT.lt", "6550bb5d0866c362", .domain "positive size"⟩,
  ⟨anchor, .statement, "⊢", "56c5e32216032ca2", .semantic "original production safety"⟩,
  ⟨anchor, .decidable, "Nat.decLt", "-", .kernel⟩] ++
  [(family, "ea8b1cab9b84c9d6"), (anchor, "89bcaad483e91e17")].flatMap fun (ep,h) => [
    ⟨ep, .conditional, "⊢>Pipeline.Surface.ElabSafe stuck term", h,
      .semantic "plain and Safe for the accepted model, see safetyProjection"⟩,
    ⟨ep, .opaque, "opaque Pipeline.Surface.Tr.retype", "-",
      .semantic "unused IR placement, see safetyProjection"⟩]

run_cmd do
  Induction.audit ``safetyProjection
  Induction.audit ``Bridge.Generated.realized
  Induction.audit ``Bridge.Generated.everyPositive
  Induction.audit ``Bridge.Generated.originalVerdict

run_cmd Lean.Elab.Command.liftTermElabM do
  let errors ← StatementAudit.check [family, anchor] [``summary] ledger [``raw]
    (some [(family, ``familyReference), (anchor, ``anchorReference)])
    (some (policy, [`InductionSelect, `ParametricInput]))
  unless errors.isEmpty do throwError "production endpoint audit failed: {errors}"
  IO.FS.writeFile "production.checked" s!"{family}\n{anchor}\n"

end F0029.Installed
