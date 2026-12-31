import CheckBytes
import StepStatementV11

/-! Experimental dispatch on one decoded graph. No proposal, search result,
budget or version hint is an input. A reservation is a refusal. -/
namespace F0.V11.Compiled.Routing

open Surface (Graph)
open SourceDraft (Setting omitted)
open SourceStatementV11 (slots)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

inductive Family where
  | plainV1 | filtersV2 | reservedSteps
  deriving DecidableEq, Repr

inductive Problem where
  | unknownModel | unknownSetting | invalid (why : String)
  | emptyListing (key : String) | pending | omittedSettings (xs : List Setting)
  | mixed | unreadable | coverage
  deriving DecidableEq, Repr

/-- Keep the canonical entries with their positions, the original source,
all ordered filters (including duplicates), and the actual compiled tables. -/
structure Selection where
  family : Family
  plan : Loading.Plan
  filters : List Filter
  steps : StepContext
  duties : List Duty

inductive Rejection where
  | unsupported (why : Problem)
  | reserved (request : Selection)

/-- The state reader omits a judged step listing. Filters instead remain
in its checked partition and may act on either states or transitions. -/
inductive Shape : Family → List Filter → Option Listing → List Setting → Prop where
  | plain : Shape .plainV1 [] none []
  | filtered (f fs) : Shape .filtersV2 (f :: fs) none []
  | steps (l : Listing) (nonempty : l.names ≠ []) :
      Shape .reservedSteps [] (some l) [("step_properties", l.position)]

def classify (fs : List Filter) (rules : Option Listing) (xs : List Setting) :
    Except Problem Family :=
  match rules with
  | none =>
    if xs = [] then
      match fs with
      | [] => .ok .plainV1
      | _ :: _ => .ok .filtersV2
    else .error (.omittedSettings xs)
  | some l =>
    if l.names = [] then .error (.emptyListing "step_properties") else
    if xs = [("step_properties", l.position)] then
      match fs with
      | [] => .ok .reservedSteps
      | _ :: _ => .error .mixed
    else .error (.omittedSettings xs)

theorem classify_sound {fs rules xs k} (ok : classify fs rules xs = .ok k) :
    Shape k fs rules xs := by
  cases rules with
  | none =>
    simp only [classify] at ok
    split at ok <;> try contradiction
    subst xs
    cases fs <;> cases ok <;> constructor
  | some l =>
    simp only [classify] at ok
    split at ok <;> try contradiction
    rename_i names
    split at ok <;> try contradiction
    subst xs
    cases fs <;> cases ok
    exact .steps l names

-- These diagnostics only refine an existing refusal of the source reader.
def admissionError (why : String) : Problem :=
  if why = "empty constraints" then .emptyListing "constraints"
  else if why = "empty step_constraints" then .emptyListing "step_constraints"
  else if why.startsWith "unknown: " then .unknownSetting
  else .invalid why

/-- Classify the complete plan before deciding whether it can be dispatched. -/
def inspectPlan (g : Graph) (m : String) : Except Problem Selection :=
  if !g.models.contains m then .error .unknownModel else
  match prepare g m with
  | .error why => .error (admissionError why)
  | .ok (plan, fs) =>
    if plan.pending.isEmpty = true then
      match readS g m with
      | .error _ => .error .unreadable
      | .ok s =>
        if s.context.base.scope = coverageOf plan then
          match classify fs s.setting (omitted plan) with
          | .error why => .error why
          | .ok k => .ok ⟨k, plan, fs, s, dutiesOf s.context.base⟩
        else .error .coverage
    else .error .pending

/-- The sole dispatch decision. Only plain and filtered requests can proceed. -/
def route (g : Graph) (m : String) : Except Rejection Selection :=
  match inspectPlan g m with
  | .error why => .error (.unsupported why)
  | .ok x =>
    if x.family = .reservedSteps then .error (.reserved x) else .ok x

/-- A source specification independent of the dispatch algorithm. Full here
accounts for the step listing in the reserved family as well. -/
structure Exact (g : Graph) (m : String) (x : Selection) : Prop where
  description : StepStatementV11.Describes g m .Full (slots x.filters) x.steps.setting []
    x.plan x.filters
  shape : Shape x.family x.filters x.steps.setting (omitted x.plan)
  bound : BoundS g m (coverageOf x.plan) x.steps
  states : readC g m = .ok x.steps.context
  duties : x.duties = dutiesOf x.steps.context.base
  ordered : x.steps.context.constraints.map (·.source) = x.filters
  predicates : ∀ k ∈ x.steps.context.constraints,
    Names x.plan m x.steps.context.base k.source k.pred
  methods : x.steps.properties.map (·.name) = x.steps.names
  positions : x.steps.properties.map (·.slot) = List.range x.steps.names.length
  functions : ∀ k ∈ x.steps.properties, ∃ env owner, Reads x.plan m env owner ∧
    predicateNamed env owner k.name .step = .ok k.pred ∧ Compiles env x.steps.table k.pred

theorem inspectPlan_sound {g m x} (ok : inspectPlan g m = .ok x) : Exact g m x := by
  unfold inspectPlan at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i plan fs prep
  split at ok <;> try contradiction
  rename_i clear
  split at ok <;> try contradiction
  rename_i s rd
  split at ok <;> try contradiction
  rename_i cov
  split at ok <;> try contradiction
  rename_i k choice
  cases ok
  have rc := readS_context rd
  obtain ⟨order, preds⟩ := attached prep rc
  obtain ⟨rules, methods, positions, functions⟩ := attachedS prep rd
  have shape := classify_sound choice
  refine ⟨⟨prep, prepare_source prep, ?_, (List.isEmpty_iff.mp clear).symm, rfl, rules,
    StepStatementV11.prepare_reads prep⟩, shape, ⟨rd, cov⟩, rc, rfl, order, preds,
    methods, positions, functions⟩
  change [] = (omitted plan).filter (·.1 != "step_properties")
  generalize omitted plan = xs at shape ⊢
  generalize s.setting = l at shape
  cases shape <;> rfl

theorem exact_unique {g m a b} (ha : Exact g m a) (hb : Exact g m b) : a = b := by
  have unique : ∀ {i j fs rules xs}, Shape i fs rules xs → Shape j fs rules xs → i = j := by
    intro i j fs rules xs hi hj
    cases hi <;> cases hj <;> rfl
  cases a
  cases b
  have plans := Except.ok.inj (ha.description.prepared.symm.trans hb.description.prepared)
  have contexts := Except.ok.inj (ha.bound.1.symm.trans hb.bound.1)
  dsimp only at plans contexts
  cases plans
  cases contexts
  have kinds := unique ha.shape hb.shape
  have duties := ha.duties.trans hb.duties.symm
  dsimp only at kinds duties
  cases kinds
  cases duties
  rfl

theorem route_sound {g m x} (ok : route g m = .ok x) :
    Exact g m x ∧ x.family ≠ .reservedSteps ∧ ∀ y, Exact g m y → y = x := by
  unfold route at ok
  split at ok <;> try contradiction
  rename_i p inspected
  split at ok <;> try contradiction
  rename_i enabled
  cases ok
  have h := inspectPlan_sound inspected
  exact ⟨h, enabled, fun _ hy => exact_unique hy h⟩

theorem route_reserved {g m x} (stop : route g m = .error (.reserved x)) :
    Exact g m x ∧ x.family = .reservedSteps := by
  unfold route at stop
  split at stop
  · cases stop
  rename_i p inspected
  split at stop <;> try contradiction
  rename_i steps
  cases stop
  exact ⟨inspectPlan_sound inspected, steps⟩

end F0.V11.Compiled.Routing
