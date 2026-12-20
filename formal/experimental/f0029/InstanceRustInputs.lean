import InstanceRustReaders

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Instance.Run (header idx initDecl annotations)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
set_option cbv.maxSteps 180000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def layout := Instance.Run.checked.source.plan.state.core
def behavior := selectedBehavior header.init header.next initDecl Instance.Run.next

theorem noGenerated (v : Log) :
    Tr.typeOkOf (finalLog v) (.def_ idx) layout 0 = .ok none := by
  kernel_rfl

theorem noOffset (v : Log) (h : TranslationInputs (finalLog v)) :
    CertifiedRun.generated (finalLog v) = .ok [] := by
  unfold CertifiedRun.generated
  have ok : Tr.typeOkOf (finalLog v) (.def_ idx) Instance.Run.checked.source.plan.state.core
      (selectedBehavior header.init header.next initDecl Instance.Run.next).init.2.1 = .ok none :=
    noGenerated v
  simp only [Bind.bind,Except.bind,h.state,h.behavior,ok]
  rfl

theorem noEffects (v : Log) (file : Tr.E Pipeline.Surface.File) (model : String) :
    Tr.disciplineOf (finalLog v) file model = .ok () := by
  rfl

#print axioms noGenerated
#print axioms noEffects
run_cmd Induction.audit ``noGenerated
run_cmd Induction.audit ``noOffset
run_cmd Induction.audit ``noEffects

/-- Fix the actual returned state without reducing the hash maps used
    to build it. Its observations are supplied by the recording proof. -/
noncomputable def log := Classical.choose readyForTranslation
noncomputable def recordedState : St := finalLog log

theorem passedState : Residual true recordedState :=
  (Classical.choose_spec readyForTranslation).1

theorem reads : TranslationInputs recordedState := translationInputs passedState

theorem recordedTypes : recordedState.types = Instance.Run.typed.types := by kernel_rfl

theorem noOpaque : recordedState.opaqueTys = {} := by kernel_rfl
theorem noDerived : recordedState.derived = [] := by kernel_rfl
theorem noOps : recordedState.fxOps = [] := by kernel_rfl

theorem bareAtoms : recordedState.atomBases = [] := reads.ordinary.bases

deriving instance Lean.ToExpr for Check.Ty
deriving instance Lean.ToExpr for Check.Res

def typeNote (p : Span) := annotations.ty (slot p)
def resolutionNote (p : Span) := annotations.res (slot p)
def patternNote (p : Span) := annotations.pat (slot p)

-- A closed-site reduction follows the stock literal simprocs. The
-- proposed answer must be definitionally equal to the lookup. The
-- only proof returned is reflexivity, checked by the kernel.
open Lean.Meta in
def readSite {α : Type} [Lean.ToExpr α] (lookup : Span → α) : Sym.Simp.Simproc := fun e => do
  let_expr _root_.Surface.Span.mk lo hi := e.appArg! | return .rfl
  let some a := Sym.getNatValue? lo | return .rfl
  let some b := Sym.getNatValue? hi | return .rfl
  let answer ← Sym.share <| Lean.toExpr (lookup ⟨a,b⟩)
  return .step answer (← Sym.mkEqRefl answer)

cbv_simproc_decl fastTy (typeNote _) := readSite typeNote
cbv_simproc_decl fastRes (resolutionNote _) := readSite resolutionNote
cbv_simproc_decl fastPat (patternNote _) := readSite patternNote

theorem tyRead (u locals fn self stack recs consts met key depth reserved p) :
    (Tr.Cx.mk recordedState u locals fn self stack recs consts met key depth reserved).tyAtRec 0 p =
    typeNote p :=
  (reads.lookups _ rfl p).1

theorem resRead (u locals fn self stack recs consts met key depth reserved p) :
    (Tr.Cx.mk recordedState u locals fn self stack recs consts met key depth reserved).resAtRec 0 p =
    resolutionNote p :=
  (reads.lookups _ rfl p).2.1

theorem patTyRead (u locals fn self stack recs consts met key depth reserved p) :
    (Tr.Cx.mk recordedState u locals fn self stack recs consts met key depth reserved).patTyRec 0 p =
    patternNote p :=
  (reads.lookups _ rfl p).2.2.1

theorem wantRead (u locals fn self stack recs consts met key depth reserved p) :
    (Tr.Cx.mk recordedState u locals fn self stack recs consts met key depth reserved).wantAtRec 0 p =
    none :=
  (reads.lookups _ rfl p).2.2.2

-- Reify the reader outputs once. The three equalities below check
-- these proposals against the original inputs to translation.
deriving instance Lean.ToExpr for TypedTLA.Ty
elab "layout%" : term => return Lean.toExpr layout
elab "init%" : term => return Lean.toExpr behavior.init
elab "next%" : term => return Lean.toExpr behavior.next
def stateTy : TypedTLA.Ty := layout%
def startFn : Tr.ResolvedFn := init%
def stepFn : Tr.ResolvedFn := next%

theorem compactLayout : layout = stateTy := by kernel_rfl
theorem compactInit : behavior.init = startFn := by kernel_rfl
theorem compactNext : behavior.next = stepFn := by kernel_rfl

#print axioms reads
#print axioms compactLayout
run_cmd Induction.audit ``reads
run_cmd Induction.audit ``compactLayout
run_cmd Induction.audit ``compactInit
run_cmd Induction.audit ``compactNext

end F0029.RustSearch.Kernel
