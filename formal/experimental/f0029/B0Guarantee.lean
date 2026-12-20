import B0Admission
import RustSearch
import Induction

/-! Frozen production obligations. Only this layer needs the consumers.
    These are types for future proofs. No implementation or witness is assumed. -/
namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

def Plain (g : Graph) (m : String) : Prop :=
  ∃ st, Check.checkModel g m false = .ok st

/-- A separate, stronger checker question. No use in LanguageGuarantee. -/
def OrdinaryComplete : Prop :=
  ∀ g m q, SpecB0 g m q → Within language q → Plain g m

structure Payload (g : Graph) (m : String) where
  checked : Machine.Checked g m
  recorded : Check.St
  full : Tr.TFull
  candidate : Pipeline.Model

variable {g : Graph} {m : String}

def encode (σ : State n) : TypedTLA.Val :=
  tupV ((List.ofFn σ).map TypedTLA.Val.bool)

def sourceEncode (q : Reading) (σ : State q.program.fields.length) : SourceSem.Val :=
  .record q.source.record.name.text (q.program.fields.map Ident.text)
    (.ofList ((List.ofFn σ).map SourceSem.Val.bool))

def Reference.ref (r : Reference) : Frame.Ref :=
  ⟨r.owner,r.member,r.path,r.expr⟩

def Reference.qualified (r : Reference) := r.owner.text ++ "::" ++ r.member.text

def Occurrence.request (o : Occurrence) : Scope.RequestOcc :=
  ⟨.invariants,o.entry,o.index,o.written.ref.expr⟩

/-- Equalities of full outcomes include multiplicity, absence of faults
    and gaps, and the order of every requested Boolean. -/
def Agrees (p : Program) (M : Pipeline.Model) : Prop :=
  M.evA (fun _ => none) M.init = ([encode p.initial],false) ∧
  ∀ σ : State p.fields.length,
    M.evA (Pipeline.Model.env (encode σ)) M.next = ([encode (advance p σ)],false) ∧
    M.invs.map (M.ev (Pipeline.Model.env (encode σ))) =
      (observations p σ).map fun b => .ok (.bool b)

def SourceAgrees (g : Graph) (m : String) (q : Reading) : Prop :=
  ∃ ctx, SourceSem.load g m = .ready ctx [sourceEncode q q.program.initial] ∧
    ctx.frame.unit = g.entry ∧ ctx.frame.state = q.source.record ∧
    ctx.frame.requests.map Prod.fst = (inventory q.program).map Occurrence.request ∧
    ctx.frame.requests.map (fun r => (r.2.name,r.2.span)) =
      (inventory q.program).map (fun o => (o.declaration.name,o.declaration.site)) ∧
    ∀ σ, SourceSem.step ctx (sourceEncode q σ) =
        .done [sourceEncode q (advance q.program σ)] false ∧
      SourceSem.preds ctx (sourceEncode q σ) =
        (observations q.program σ).map fun b => SourceSem.predOf (.ok (.bool b))

structure Preserves (q : Reading) (a : Payload g m) : Prop where
  faithful : ∀ σ τ : State q.program.fields.length, encode σ = encode τ → σ = τ
  named : ∀ σ τ, sourceEncode q σ = sourceEncode q τ → σ = τ
  source : SourceAgrees g m q
  core : Agrees q.program a.checked.model
  production : Agrees q.program a.full.model.M
  safe : Pipeline.Safe a.checked.model ↔ SourceSem.Safe g m
  safeC : Pipeline.SafeC a.full.model.M ↔ SourceSem.Safe g m

/-- trFull retains a successfully translated empty list of inductive
    conjuncts. Failure to translate them would give none. -/
def NoExtras (t : Tr.TFull) : Prop :=
  t.assumptionsOnly = false ∧ t.ignored = [] ∧ t.propErrs = [] ∧ t.props = [] ∧
  t.stabs = [] ∧ t.leads = [] ∧ t.inductiveInv = some [] ∧ t.rankings = .ok [] ∧
  t.constraintNames = [] ∧ t.stepConstraintNames = [] ∧ t.stepPropNames = [] ∧
  t.terminalName = none ∧ t.model.M.plain = true ∧ t.model.M.assumes = [] ∧ t.model.M.fairness = [] ∧
  t.model.M.deadlock = false

/-- Both written spans stay in the frame. Resolution identifies the original
    method, and the translated claim carries the path span and physical slot. -/
structure RetainsExactly (q : Reading) (a : Payload g m) : Prop where
  selected : g.models = [m] ∧ a.recorded.model.name = q.source.model.name ∧
    a.recorded.model.entries = q.source.model.entries
  layout : a.full.state = q.source.record.name.text ∧
    a.full.model.S = Front.tupTy (List.replicate q.program.fields.length .bool) ∧
    a.checked.source.plan.state.core = a.full.model.S
  clean : a.recorded.effects = [] ∧ a.recorded.wantAt.isEmpty = true ∧ NoExtras a.full
  actions : a.checked.source.frame.header.init = q.source.initial.ref ∧
    a.checked.source.frame.header.next = q.source.step.ref ∧ a.checked.model.deadlock = false
  resolved : ∀ r ∈ references q, ∃ f ∈ q.source.methods.items,
    f.name.text = r.member.text ∧ CertifiedRun.resolve a.recorded r.ref.expr = .ok (f,0,r.qualified)
  requests : a.checked.source.frame.header.invs =
      (inventory q.program).map (·.written.ref) ∧
    CertifiedRun.refs a.recorded "invariants" =
      (inventory q.program).map (·.written.ref.expr) ∧
    a.full.invNames = (inventory q.program).map (·.written.member.text)
  slots : a.checked.source.plan.generated = none ∧ CertifiedRun.generated a.recorded = .ok [] ∧
    (∀ i, a.checked.source.index i = i) ∧ a.checked.model.invs.length = q.program.requests.length
  claims : ∃ cs, CertifiedRun.claims a.recorded a.full = .ok cs ∧
    cs.map CertifiedRun.Claim.pred = a.full.model.M.invs ∧
    cs.map (fun c => (c.key,c.unit,c.lo,c.hi,c.slot)) =
      (inventory q.program).map fun o =>
        (o.written.qualified,0,o.written.path.lo,o.written.path.hi,o.index)

structure Built (q : Reading) (a : Payload g m) : Prop where
  ordinary : Plain g m
  produced : Machine.produce g m = some a.checked
  ready : Finite.ready a.checked = true
  recording : Check.checkModel g m true = .ok a.recorded
  front : Front.run g m = .ok a.recorded
  translated : Tr.trFull a.recorded = .ok a.full
  accepted : Tr.accept g m = .ok a.full
  typed : a.full.model.M.Typed a.full.model.S
  same : a.full.model.M = a.candidate
  retains : RetainsExactly q a
  preserves : Preserves q a

inductive Answer (g : Graph) (m : String) where
  | ok (a : Payload g m)
  | excluded (r : Reason)
  | failure

abbrev Elaborator := (g : Graph) → (m : String) → Answer g m

/-- Fix the language profile here so choosing a smaller profile cannot
    discharge completeness. Successful answers are constrained on all inputs. -/
structure LanguageGuarantee (run : Elaborator) : Prop where
  complete : ∀ g m q, Plain g m → SpecB0 g m q → Within language q →
    ∃ a, run g m = .ok a ∧ Built q a
  sound : ∀ g m a, run g m = .ok a →
    ∃ q, SpecB0 g m q ∧ Within language q ∧ Built q a
  exclusion : ∀ g m r, Plain g m →
    (run g m = .excluded r ↔ FirstExclusion language g m r)

/-- A failure or a different reason cannot satisfy the contract. -/
theorem LanguageGuarantee.refuses {run} (h : LanguageGuarantee run)
    (plain : Plain g m) (outside : ¬ Eligible language g m) :
    ∃ r, FirstExclusion language g m r ∧ (∀ s, FirstExclusion language g m s → s = r) ∧
      classify language g m = .excluded r ∧ run g m = .excluded r := by
  obtain ⟨r,first,unique,actual⟩ := B0.exclusion outside
  exact ⟨r,first,unique,actual,(h.exclusion g m r plain).mpr first⟩

run_cmd Induction.audit ``LanguageGuarantee.refuses
#print axioms LanguageGuarantee.refuses
end F0029.B0
