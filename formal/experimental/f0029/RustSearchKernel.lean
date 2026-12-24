import RustSearchQuote
import RustSearchChunks

/- Diagnostic only. The executable proposes the packet, model and
   result. The kernel checks the rows and makes the production premises
   explicit. Nothing in this module issues a receipt. -/
namespace F0029.RustSearch.Kernel
open Pipeline Pipeline.Surface TypedTLA
open SourceSem.Outcome (agrees)

def Components (p : Packet) (M : Model) (r : Result) : Prop :=
  ∃ a : Inputs p M, agrees p.graph p.id.model a.binding = true ∧ RowEvidence p a p.answer r

def checkInputs (p : Packet) (M : Model) :
    Except String {a : Inputs p M // agrees p.graph p.id.model a.binding = true} := do
  let ⟨ho⟩ ← requireFact "wrong observed invocation or result" (Observed p)
  let ⟨b,hb⟩ ← admitEngine p
  let a ← loadInputs p M ho b hb
  let ⟨agree⟩ ← requireFact "source slots or deadlock policy"
    (agrees p.graph p.id.model a.binding = true)
  return ⟨a,agree⟩

def checkComponents (p : Packet) (M : Model) :
    Except String {r : Result // Components p M r} := do
  let ⟨a,agree⟩ ← checkInputs p M
  let ⟨r,h⟩ ← validateRows p a p.answer
  return ⟨r,a,agree,h⟩

def confirms (p : Packet) (M : Model) (r : Result) : Bool :=
  match checkComponents p M with
  | .ok actual => decide (actual.val = r)
  | .error _ => false

theorem confirms_sound {p : Packet} {M : Model} {r : Result}
    (h : confirms p M r = true) : Components p M r := by
  unfold confirms at h
  cases e : checkComponents p M with
  | error msg => rw [e] at h; cases h
  | ok actual =>
    rw [e] at h
    have equal : actual.val = r := of_decide_eq_true h
    exact equal ▸ actual.property

/-- The alignment premise ranges only over the unique admitted binding
    and produced core. The component proof supplies both witnesses. -/
theorem Components.establish {p : Packet} {M : Model} {r : Result}
    (h : Components p M r) {plain st t}
    (accepted : _root_.Surface.Check.checkModel p.graph p.id.model false = .ok plain)
    (recorded : Front.run p.graph p.id.model = .ok st)
    (translated : Tr.accept p.graph p.id.model = .ok t)
    (same : t.model.M = M)
    (inventory : ∀ b c, _root_.Scope.Bound limits p.graph p.call b →
      Machine.produce p.graph p.id.model = some c → align p st t b c = .ok ()) :
    Established p r := by
  subst M
  obtain ⟨a,agree,rows⟩ := h
  let v : Links p := ⟨a.observation,plain,accepted,st,recorded,t,translated,
    a.ir,a.loaded,a.lowered,a.core,a.produced,a.ready,a.binding,a.bound,a.engine,
    inventory a.binding a.core a.bound a.produced⟩
  exact ⟨v,attach v agree rows⟩

deriving instance Lean.ToExpr for ArithMode
deriving instance Lean.ToExpr for BvArithOp
deriving instance Lean.ToExpr for BvBitOp
deriving instance Lean.ToExpr for TypedTLA.Expr
deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Fair
deriving instance Lean.ToExpr for IntMode
deriving instance Lean.ToExpr for Cfg
deriving instance Lean.ToExpr for Model

elab "rustComponents%" : term => do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  let a ← IO.ofExcept (prepare p)
  let result ← IO.ofExcept (inspect p)
  return Lean.toExpr (p,a.translation.model.M,result)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def capture : Packet × Model × Result := rustComponents%
def proposedPacket : Packet × Result := (capture.1,capture.2.2)

/-- Reuse the same preflight for both forms of evidence. -/
theorem fromInputs {p : Packet} {M : Model} {r : Result}
    (input : {a : Inputs p M // agrees p.graph p.id.model a.binding = true})
    (rows : RowEvidence p input.val p.answer r) : Components p M r :=
  ⟨input.val, input.property, rows⟩

open Lean Elab Tactic in
elab "certifyRows" : tactic => do
  match capture.1.answer with
  | .deadlock .. | .invariant .. => evalTactic (← `(tactic| exact confirms_sound (by decide +kernel)))
  | .closure xs =>
    let p := capture.1
    let some ss := sourceRows p.program xs | throwError "unsupported state representation"
    let widths := SourceSem.Chunks.plan p.graph p.id.model ss 112
    logInfo m!"checking {xs.length} rows in chunks {widths.toList}"
    evalTactic (← `(tactic|
      refine fromInputs
        ((checkInputs capture.1 capture.2.1).toOption.get (by decide +kernel))
        ?_))
    evalTactic (← `(tactic|
      refine validates _
        ((checkedOk "IR load" (SpockIR.Ctx.load capture.1.program)).toOption.get (by decide +kernel))
        (rawRows capture.1.answer)
        ((sourceRows capture.1.program (rawRows capture.1.answer)).getD [])
        rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) ?_ ?_))
    dischargeScans widths

theorem checked : Components capture.1 capture.2.1 capture.2.2 := by certifyRows

-- Even a singleton has evidence to remove. Keep the closure count
-- consistent and the reported invariant unchanged.
private def emptyEvidence (p : Packet) : Packet :=
  match p.answer with
  | .closure _ => {p with answer := .closure [], distinct := 0}
  | .deadlock _ => {p with answer := .deadlock []}
  | .invariant name _ => {p with answer := .invariant name []}

theorem missingEvidence :
    (checkComponents (emptyEvidence capture.1) capture.2.1).toOption.isNone = true := by
  decide +kernel

theorem missingPredicates :
    (checkComponents capture.1 {capture.2.1 with invs := []}).toOption.isNone = true := by
  decide +kernel

#print axioms checked
#print axioms Components.establish

run_cmd do
  for decl in [``checked, ``Components.establish, ``missingEvidence, ``missingPredicates] do
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "unapproved dependency in {decl}"

end F0029.RustSearch.Kernel
