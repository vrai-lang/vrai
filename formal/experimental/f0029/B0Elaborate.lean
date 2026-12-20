import B0Safety

/-! Executable composition and the remaining universal obligations.
    This is a sufficient condition for the frozen contract, not its
    unconditional proof. -/
namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

def compile (g : Graph) (m : String) : Option (Payload g m) := do
  let .ok _ := Check.checkModel g m false | none
  let some c := Machine.produce g m | none
  guard (Finite.ready c)
  let .ok st := Check.checkModel g m true | none
  let .ok t := Tr.trFull st | none
  return ⟨c,st,t,t.model.M⟩

def elaborate : Elaborator := fun g m =>
  match classify language g m with
  | .excluded r => .excluded r
  | .ok _ => match compile g m with
    | some a => .ok a
    | none => .failure

variable {g : Graph} {m : String} {q : Reading} {st : Check.St} {a : Payload g m}

theorem elaborate_exclusion (r : Reason) :
    elaborate g m = .excluded r ↔ FirstExclusion language g m r := by
  rw [← classify_excluded]
  unfold elaborate
  cases classify language g m <;> cases compile g m <;> simp

theorem Built.compiled (h : Built q a) : compile g m = some a := by
  obtain ⟨s,ok⟩ := h.ordinary
  simp only [compile,ok,h.produced,h.ready,h.recording,h.translated,h.same]
  rfl

theorem Built.returned (h : Built q a) (spec : SpecB0 g m q) (bound : Within language q) :
    elaborate g m = .ok a := by
  rw [elaborate,classify_ok.mpr ⟨spec,bound⟩,h.compiled]

theorem elaborate_origin (h : elaborate g m = .ok a) :
    Plain g m ∧ ∃ q, SpecB0 g m q ∧ Within language q := by
  unfold elaborate at h
  split at h <;> try contradiction
  rename_i q ok
  refine ⟨?_,q,classify_ok.mp ok⟩
  cases eq : Check.checkModel g m false with
  | ok st => exact ⟨_,eq⟩
  | error _ => simp [compile,eq] at h

/-- Recording from the proved declaration table. In particular, this
    obligation does not require the caller to supply successful recording. -/
def BodyPass : Prop :=
  ∀ g m q, Plain g m → SpecB0 g m q → Within language q →
    ∃ info last, Family.Decl.bodies.run (tableState g q.source true) = .ok (info,last) ∧
      Recorded g q {last with effects := []}

def LocalTranslation : Prop :=
  ∀ g m q st, Plain g m → SpecB0 g m q → Within language q →
    Check.checkModel g m true = .ok st → Recorded g q st →
    ∃ b : Parts q st, Agrees q.program b.model.M

def CoreEvaluation : Prop :=
  ∀ g m q (c : Machine.Checked g m), SpecB0 g m q → Within language q →
    OriginAgreement q c.source → RequestAgreement q c.source → Agrees q.program c.model

def SourceEvaluation : Prop :=
  ∀ g m q, Plain g m → SpecB0 g m q → Within language q → SourceAgrees g m q

theorem build_of_passes (body : BodyPass) (localTr : LocalTranslation)
    (core : CoreEvaluation) (source : SourceEvaluation)
    (plain : Plain g m) (spec : SpecB0 g m q) (bound : Within language q) :
    ∃ a, elaborate g m = .ok a ∧ Built q a := by
  obtain ⟨rs,decls,h⟩ := spec.1
  obtain ⟨info,last,pass,recorded⟩ := body g m q plain spec bound
  have run : Check.checkModel g m true = .ok {last with effects := []} := by
    rw [(declared decls).checker_bodies plain h,pass]; rfl
  obtain ⟨b,prod⟩ := localTr g m q _ plain spec bound run recorded
  obtain ⟨c,origin,requests⟩ := source_has_checked spec bound
  have sem : Preserves q (payload c b) :=
    independent_preservation origin b.clean (source g m q plain spec bound)
      (core g m q c spec bound origin requests) prod
  have built := recorded.build plain spec bound b origin requests run sem
  exact ⟨_,built.returned spec bound,built⟩

theorem guarantee_of_passes (body : BodyPass) (localTr : LocalTranslation)
    (core : CoreEvaluation) (source : SourceEvaluation) : LanguageGuarantee elaborate := by
  have complete := fun g m q => @build_of_passes g m q body localTr core source
  refine ⟨complete,?_,fun _ _ r _ => elaborate_exclusion r⟩
  intro g m a ok
  obtain ⟨plain,q,spec,bound⟩ := elaborate_origin ok
  obtain ⟨b,run,built⟩ := complete g m q plain spec bound
  cases Answer.ok.inj (run.symm.trans ok)
  exact ⟨q,spec,bound,built⟩

run_cmd Induction.audit ``elaborate_exclusion
run_cmd Induction.audit ``guarantee_of_passes
#print axioms elaborate_exclusion
#print axioms guarantee_of_passes
end F0029.B0
