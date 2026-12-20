import StatementAudit

/- Reviewed module allowlists for the F0029 public endpoints (#577,
#491 requirements 1 to 3). Each list names the definitions a reader reviews
as the meaning of a claim, and the only modules that meaning may come from.
The audit walks the entries inside these modules, independently of the
endpoints, and rejects any statement that reaches a declaration outside that
walk. An unused entry or module, or an entry that leaves the listed modules,
also fails. Review a change to these lists like a statement change. -/
namespace F0029.StatementAudit.Allowlist
open Lean

/-- The typed model producer every machine claim is stated over: surface
syntax, the F0029 checked model and its source semantics, and the Typed TLA
semantics it evaluates in. `TypedTLA.Inductive` supplies `Reachable`, which
the safety meaning needs (#491 requirement 2). -/
def machine : List Name := [
  -- Surface syntax of the quoted graph, and the producer's limits.
  `Surface.Syntax, `Pipeline.Surface.Limits,
  -- The F0029 producer: raw input, resolution, typing and lowering into a checked model.
  `Raw, `Provider, `Source, `Frame, `Assignment, `Callable, `Rows, `Slice, `Specialization,
  `Producer, `ModelResolve, `ModelSource, `ModelDeclarations, `ModelInputs, `ModelScalar,
  `ModelBlocks, `ModelPiece, `ModelEvidence, `ModelLink, `ModelLoad, `ModelLower, `ModelCheck,
  `ModelMeaning,
  -- Typed TLA values, typing and evaluation, and reachability.
  `TypedTLA.Syntax, `TypedTLA.Order, `TypedTLA.Mode, `TypedTLA.Eval, `TypedTLA.Actions,
  `TypedTLA.TypingM, `TypedTLA.Inductive,
  -- The target model, its typing judgment and safety.
  `Pipeline.Model, `Pipeline.Typing]

/-- Finite verdicts: the certificate tree, trace replay and the checker. -/
def finiteModules : List Name := machine ++ [
  `FiniteVerdict, `ModelVerdicts, `Pipeline.Check, `Pipeline.Replay, `Pipeline.Tree]

/-- The elaboration theorems: F0029 source terms, their translation and
Typed TLA typing. -/
def elaboration : Allowlist where
  entries := [`F0029.translate, `F0029.Agrees, `F0029.layout, `F0029.Assignment.translate,
    `F0029.Assignment.Agrees, `F0029.Assignment.Valid, `TypedTLA.HasType]
  modules := [`Source, `Assignment, `Base, `Rows, `Elaboration, `Extension,
    `TypedTLA.Syntax, `TypedTLA.Order, `TypedTLA.Mode, `TypedTLA.Eval]

/-- A finite closure or failure claim and the generic lemma behind it. -/
def finite : Allowlist where
  entries := [`F0029.Finite.Certified, `F0029.Finite.ready, `F0029.Finite.accepts,
    `Surface.Graph.models]
  modules := finiteModules

/-- The filtered finite claim adds the model constraints. -/
def filtered : Allowlist where
  entries := [`F0029.Finite.Filtered.CertifiedFiltered, `F0029.Finite.Filtered.acceptsFiltered,
    `F0029.Finite.ready]
  modules := finiteModules ++ [`FilteredVerdict, `ModelConstraintInput, `ModelConstraints,
    `Pipeline.Constrained]

/-- The induction result and the driver's views of the request. -/
def inductionEntries : List Name := [`F0029.Induction.Result, `F0029.Induction.Initialization,
  `F0029.Induction.Preservation, `F0029.Induction.Safety, `F0029.Driver.views,
  `F0029.Driver.Views.requested, `F0029.Driver.Views.strengthened]

def inductionModules : List Name := machine ++ [`DriverInput, `Induction]

def fixedInduction : Allowlist where
  entries := inductionEntries
  modules := inductionModules

/-- The family claim also states each member's size and atom layout. -/
def parametric : Allowlist where
  entries := inductionEntries ++ [`F0029.Frame.Header.atomSpan, `F0029.Machine.Source.index]
  modules := inductionModules

/-- A replayed family member: its finite failure certificate and the
derivation the driver compared with the request. -/
def replay : Allowlist where
  entries := [`F0029.Finite.Certified, `F0029.Driver.views, `F0029.Driver.Views.strengthened,
    `F0029.Frame.Header.atomSpan, `F0029.Machine.Derivation.predicates,
    `F0029.Machine.Derivation.functions, `F0029.Machine.Derivation.helpers,
    `F0029.Machine.Derivation.methods, `F0029.Machine.Derivation.ranges]
  modules := finiteModules ++ [`DriverInput]

/-- The installed Rust search claim, `Established`. Its links carry the
plain checker, the production translation, the IR loader and the F0020
lowering check, so their executable definitions are part of the meaning.
`Pipeline.Fx` is listed because `Tr.accept` reaches `Pipeline.OpName`
through `Surface.opName` (#491 requirement 3). `Pipeline.Layout` and
`Pipeline.Surface.SeqOps` supply data helpers the lowering check calls
(`setOf`, `Seq.lit`), and only declarations reached from `Established`
are admitted from them (#491 requirement 1). -/
def rust : Allowlist where
  entries := [`F0029.RustSearch.Established]
  modules := finiteModules ++ [
    -- The packet, its links and evidence, and the replayed rows.
    `RustSearch, `RustSearchIR, `RustSearchLinks, `RustSearchPacket, `RustSearchRows,
    -- Scope admission and the engine-linked binding.
    `ScopeSyntax, `ScopeIdentity, `ScopeClassify, `ScopeFirst, `ScopeInventory, `ScopeReceipt,
    -- The independent source semantics the claim is restated in.
    `SemValue, `SemEval, `SemFrame, `SemObservation, `SemSystem, `SemCheck, `SemDomain,
    `SemEngine, `SemOutcome, `SemVerdict,
    -- The plain surface checker.
    `Surface.Pure, `Surface.Effects, `Surface.Check.Base, `Surface.Check.Expr,
    `Surface.Check.Model,
    -- The production translation and the effects it reads.
    `Pipeline.Surface.Ast, `Pipeline.Surface.Erase, `Pipeline.Surface.Encode,
    `Pipeline.Surface.Entries, `Pipeline.Surface.Handles, `Pipeline.Surface.Front,
    `Pipeline.Surface.Meaning, `Pipeline.Surface.Diff, `Pipeline.Surface.SeqOps,
    `Pipeline.Surface.Tr.Base, `Pipeline.Surface.Tr.Cx, `Pipeline.Surface.Tr.Expr,
    `Pipeline.Surface.Tr.Pattern, `Pipeline.Surface.Tr.Props, `Pipeline.Surface.Tr.Fx,
    `Pipeline.Surface.Tr.Model, `Pipeline.Surface.Tr.Full, `Pipeline.Surface.Tr.Accept,
    `Pipeline.Fx, `Pipeline.Layout, `Pipeline.Temp, `Pipeline.FreeVars, `Pipeline.Constrained,
    `Pipeline.WitnessCore,
    -- The IR program, its loader and evaluator.
    `SpockIR.Syntax, `SpockIR.Value, `SpockIR.Constraint, `SpockIR.Eval, `Pipeline.IR.Model,
    -- The F0020 lowering check and the IR verdict. The Sim, Back and
    -- Transfer modules hold helpers checkLowering calls.
    `Pipeline.Lowering.Check, `Pipeline.Lowering.Verdict, `Pipeline.Lowering.Types,
    `Pipeline.Lowering.TyEqv, `Pipeline.Lowering.AEq, `Pipeline.Lowering.Alias,
    `Pipeline.Lowering.Pattern, `Pipeline.Lowering.Quote, `Pipeline.Lowering.LiftBase,
    `Pipeline.Lowering.LiftP, `Pipeline.Lowering.LiftS, `Pipeline.Lowering.Back,
    `Pipeline.Lowering.Transfer, `Pipeline.Lowering.Sim, `Pipeline.Lowering.SimBind,
    `Pipeline.Lowering.SimCall, `Pipeline.Lowering.SimCard, `Pipeline.Lowering.SimEn,
    `Pipeline.Lowering.SimMapLit, `Pipeline.Lowering.SimMaps, `Pipeline.Lowering.SimMatch,
    `Pipeline.Lowering.SimMinMax, `Pipeline.Lowering.SimRange, `Pipeline.Lowering.SimRec,
    `Pipeline.Lowering.SimS, `Pipeline.Lowering.SimSeq, `Pipeline.Lowering.SimSets,
    `Pipeline.Lowering.SimUnion, `Pipeline.Lowering.SimUpd,
    -- The row cover and the certificate closure it checks.
    `CertifiedRun.Cover, `CertifiedRun.Request, `Certificate273.IRClosure, `Composed.Act,
    `Cert.Cert, `Cert.Compose, `Cert.Spock, `Cert.NodeCert, `Cert.Sim, `Cert.ObsFair,
    `Cert.LiveComplete, `Cert.ProgressLex]

/-! M8.2 production endpoints, audited on a detached build at 60f366d42. The
family modules each request builds are subjects: followed, never admitted. -/

/-- The claim's vocabulary: `ElabSafe` of the typed front end over the
request graph, and the family source plan the slot contract is stated over. -/
def m82Entries : List Name := [
  `Pipeline.Surface.ElabSafe, `Pipeline.Surface.Tr.Frontend.tr, `Pipeline.Surface.Tr.accept,
  `Surface.Graph, `Pipeline.Model.ev, `Pipeline.Model.env,
  `F0029.Machine.Source, `F0029.Machine.Source.index, `F0029.Machine.Source.bind,
  `F0029.Machine.Checked, `F0029.Machine.Derivation, `F0029.Machine.Term.eval,
  `F0029.Machine.Program.lookup, `F0029.Machine.produce, `F0029.Machine.Shape.core,
  `F0029.Frame.Header, `F0029.Family.Decl.key, `F0029.Family.Decl.selectedBehavior,
  `F0029.Family.Decl.source, `F0029.Family.Decl.variableAt, `F0029.Family.Decl.actorSet,
  `F0029.Family.Decl.arm?, `F0029.Family.Decl.guarded?, `F0029.Family.Decl.invocation?,
  `F0029.Driver.views, `Pipeline.Surface.Tr.Fragment.headers]

def m82Modules : List Name := [
  -- The source syntax, its checker and the typed translator.
  `Surface.Syntax, `Surface.Pure, `Surface.Effects, `Surface.Check.Base, `Surface.Check.Expr,
  `Surface.Check.Model, `Pipeline.Surface.Ast, `Pipeline.Surface.Entries,
  `Pipeline.Surface.Erase, `Pipeline.Surface.Front, `Pipeline.Surface.Handles,
  `Pipeline.Surface.Hoist, `Pipeline.Surface.Limits, `Pipeline.Surface.Meaning,
  `Pipeline.Surface.Verify, `Pipeline.Surface.Tr.Accept, `Pipeline.Surface.Tr.Base,
  `Pipeline.Surface.Tr.Cx, `Pipeline.Surface.Tr.Expr, `Pipeline.Surface.Tr.FragmentSignatures,
  `Pipeline.Surface.Tr.Full, `Pipeline.Surface.Tr.Fx, `Pipeline.Surface.Tr.Model,
  `Pipeline.Surface.Tr.Pattern, `Pipeline.Surface.Tr.Props, `Pipeline.Surface.Tr.Reading,
  -- Fields of Frontend.tr that ElabSafe does not read: the effect form, the
  -- diff reading, refinement and the symmetric model. The walk is not
  -- field-precise, so they are listed (#577 CP12 finding).
  `Pipeline.Surface.Tr.FxRefine, `Pipeline.Surface.Tr.IRDiff, `Pipeline.Surface.Tr.Refine,
  `Pipeline.Surface.Tr.Sym, `Pipeline.Surface.Diff, `Pipeline.IR.RefineSymVerify,
  `Pipeline.SymModel, `Pipeline.Fx, `Pipeline.FxLink, `Pipeline.FxModel, `Pipeline.FxTyping,
  -- The model and its semantics.
  `Pipeline.Model, `Pipeline.FreeVars, `Pipeline.Temp, `Pipeline.Typing,
  `TypedTLA.Syntax, `TypedTLA.Actions, `TypedTLA.Eval, `TypedTLA.Inductive, `TypedTLA.Mode,
  `TypedTLA.Order, `TypedTLA.TypingM,
  -- The family source plan and the declarations it is produced from.
  `Frame, `Source, `Raw, `Producer, `Provider, `Callable, `Specialization, `DriverInput,
  `ModelBlocks, `ModelCheck, `ModelDeclarations, `ModelEvidence, `ModelInputs, `ModelLink,
  `ModelMeaning, `ModelPiece, `ModelResolve, `ModelScalar, `ModelSource,
  `FamilyBehavior, `FamilyChoiceTr, `FamilyDomain, `FamilyGuard, `FamilyInline, `FamilyLinks,
  `FamilyRefs, `FamilyVariables]

def m82_publish : Allowlist := ⟨m82Entries, m82Modules⟩
def m82_tcommit : Allowlist := ⟨m82Entries, m82Modules⟩
def m82_bounded_publish : Allowlist := ⟨m82Entries, m82Modules⟩
/-! SI-05 gate at 26314a8c1: the original SpecializationAudit inventory and
Discovery.independence. The entries are the statements' own vocabulary. -/

def si05Entries : List Name := [
  `Independence.Batch, `Independence.Batch.code, `Independence.Cases.Family,
  `Independence.Cases.Family.batch, `Independence.Cases.Family.profiles, `Independence.Discovery.Execution,
  `Independence.Discovery.Execution.recording, `Independence.Discovery.Gap, `Independence.Discovery.Hit,
  `Independence.Discovery.Hit.key, `Independence.Discovery.Inventory, `Independence.Discovery.Inventory.c,
  `Independence.Discovery.Inventory.defs, `Independence.Discovery.Inventory.hits, `Independence.Discovery.Outcome,
  `Independence.Discovery.Outcome.accepted, `Independence.Discovery.assess, `Independence.Discovery.schedule,
  `Independence.General.Call, `Independence.General.Catalog.batch, `Independence.Profile,
  `Independence.Selector.Arg, `Independence.Selector.Decl, `Independence.Selector.Decl.batch,
  `Independence.Selector.Decl.key, `Independence.Selector.Decl.profile, `Independence.Selector.Recorded,
  `Independence.Selector.aliased, `Independence.Selector.args, `Independence.Selector.held,
  `Independence.Selector.mismatch, `Independence.Selector.mixed, `Independence.Selector.original,
  `Independence.Selector.reducePair, `Independence.Source.Fits, `Independence.Source.Log,
  `Independence.observeCode, `Independence.translate, `Pipeline.Model,
  `Pipeline.Surface.Tr.E, `Surface.Graph, `Surface.Span,
  `TypedTLA.EvalRes, `TypedTLA.Expr, `TypedTLA.Val,
  `TypedTLA.ValEnv]

def si05 : Allowlist where
  entries := si05Entries
  modules := [
  `Frame, `Pipeline.Constrained, `Pipeline.Fx, `Pipeline.Model,
  `Pipeline.Replay, `Pipeline.Surface.Front, `Pipeline.Surface.Limits, `Pipeline.Surface.Tr.Base,
  `Pipeline.Surface.Tr.Cx, `Pipeline.Surface.Tr.Expr, `Pipeline.Surface.Tr.Pattern, `Pipeline.Tree,
  `Provider, `Raw, `Specialization, `SpecializationAlias,
  `SpecializationBody, `SpecializationCases, `SpecializationChainJoin, `SpecializationChainRules,
  `SpecializationChainScan, `SpecializationDerivation, `SpecializationDiscoveryDeclarations, `SpecializationDiscoveryExecution,
  `SpecializationDiscoveryInventory, `SpecializationDiscoveryMeter, `SpecializationDiscoveryOccurrence, `SpecializationDiscoveryOutcome,
  `SpecializationDiscoveryPhases, `SpecializationDiscoveryProjection, `SpecializationDiscoveryQueues, `SpecializationDiscoveryReadback,
  `SpecializationDiscoveryReferences, `SpecializationDiscoverySource, `SpecializationDiscoveryTraversal, `SpecializationExecution,
  `SpecializationGeneralAdmission, `SpecializationGeneralAllocation, `SpecializationGeneralBounds, `SpecializationGeneralCatalog,
  `SpecializationGeneralDerive, `SpecializationGeneralDrain, `SpecializationGeneralPlan, `SpecializationGeneralRecording,
  `SpecializationGeneralScope, `SpecializationGeneralSignature, `SpecializationGeneralStamp, `SpecializationGeneralSyntax,
  `SpecializationGeneralValidate, `SpecializationHoldout, `SpecializationProfile, `SpecializationProjection,
  `SpecializationReduction, `SpecializationSchedule, `SpecializationSelector, `SpecializationSource,
  `SpecializationTranslation, `SpecializationTree, `Surface.Check.Base, `Surface.Check.Expr,
  `Surface.Check.Model, `Surface.Effects, `Surface.Pure, `Surface.Syntax,
  `TypedTLA.Actions, `TypedTLA.Eval, `TypedTLA.Inductive, `TypedTLA.Mode,
  `TypedTLA.Order, `TypedTLA.Syntax, `TypedTLA.TypingM,
    -- Control modules: the holdout and alias declarations the gate's
    -- fixtures state facts about are built with their helpers.
  `CallableControls, `LayoutControls, `RowControls, `SpecializationControls]

end F0029.StatementAudit.Allowlist
