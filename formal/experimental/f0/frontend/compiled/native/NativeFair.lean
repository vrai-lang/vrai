import FairMap

/-! Share the source readings across selection, proposal and replay. These
are the equations of the readers with intermediate results made arguments.
The equations are checked by definitional equality below. No search imports. -/
namespace F0.V11.Compiled.NativeFair
open Surface SourceSem Frontend Loading
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private abbrev Preparation := Except String (Loading.Plan × List Filter)
private abbrev Placement := Except Refusal (List (Obligation × Option Refined))
private abbrev Rows := Except Refusal (Expansion × List Row)
private abbrev Answers := Except Refusal (Fairness × List Answer)

private def contextOf (p₀ : Preparation) (g : Graph) (m : String) : Except Refusal Context :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match p₀ with
  | .error e => .error (.admission e)
  | .ok (p, fs) => match loadWith p m (fs.map fun f => (f.kind, f.name)) with
    | .ok (q, is) => match attach fs is with
      | some ks => .ok ⟨q, ks⟩
      | none => .error (.gap (.frame "constraint"))
    | .gap w => .error (.gap w)
    | .stop w => .error (.stop w)

private def stepsOf (p₀ : Preparation) (g : Graph) (m : String) : Except Refusal StepContext :=
  match contextOf p₀ g m with
  | .error e => .error e
  | .ok c => match p₀ with
    | .error e => .error (.admission e)
    | .ok (p, _) => match listing p m with
      | .error e => .error (.admission e)
      | .ok none => .ok ⟨c, c.base, none, []⟩
      | .ok (some l) => match loadWith p m (l.names.map (FilterKind.step, ·)) with
        | .ok (q, is) => match numbered 0 l.names is with
          | some ks => .ok ⟨c, q, some l, ks⟩
          | none => .error (.gap (.frame "step property"))
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)

private def placementOf (p₀ : Preparation) (g : Graph) (m : String) (route : Route) : Except Refusal (List (Obligation × Option Refined)) :=
  match requests g m with
  | .error e => .error (.admission e)
  | .ok qs => match route, qs with
    | .states, qs => .ok (qs.map fun q => (⟨q, .unasked⟩, none))
    | .finite, [] => .ok []
    | .finite, qs => match p₀ with
      | .error e => .error (.admission e)
      | .ok (plan, _) => match scene plan m with
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)
        | .ok (env, defs, owner) => match placeAll env defs owner qs with
          | .gap w => .error (.gap w)
          | .stop w => .error (.stop w)
          | .ok xs => .ok xs

private def refinedOf (p₀ : Preparation) (xs₀ : Placement) (g : Graph) (m : String) : Except Refusal RefineContext :=
  match stepsOf p₀ g m with
  | .error e => .error e
  | .ok s => match xs₀ with
    | .error e => .error e
    | .ok xs => .ok ⟨s, xs.map fun x => (x.1.request.at_, x.1.standing), xs.filterMap (·.2)⟩

private def rowsOf (p₀ : Preparation) (xs₀ : Placement) (m : String) : Except Refusal (Expansion × List Row) :=
  match xs₀ with
  | .error e => .error e
  | .ok xs => if xs.all (fun x => x.1.standing ≠ .fair) then .ok (.none, xs.map (rowWith (shut .constrained))) else
    match p₀ with
    | .error e => .error (.admission e)
    | .ok (plan, fs) => match leftOut plan "fairness", leftOut plan "symmetry" with
      | .error e, _ | _, .error e => .error (.admission e)
      | .ok fair, .ok symmetry =>
        if !fs.isEmpty then .ok (.none, xs.map (rowWith (shut .constrained))) else
        if symmetry.isSome then .ok (.none, xs.map (rowWith (shut .reduced))) else
        match scene plan m with
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)
        | .ok (env, defs, owner) => match declAt env owner with
          | none => .error (.gap (.name owner))
          | some state => match expansionOf env defs state fair with
            | .error w => .ok (.none, xs.map (rowWith (shut (.unfair w))))
            | .ok x => .ok (x, xs.map (rowWith (judgedRow env defs owner)))

private def fairOfPlan (p₀ : Preparation) (xs₀ : Placement) (rs₀ : Rows) (g : Graph) (m : String) : Except Refusal FairContext :=
  match refinedOf p₀ xs₀ g m with
  | .error e => .error e
  | .ok c => match rs₀ with
    | .error e => .error e
    | .ok (x, rs) => .ok ⟨c, x, rs.map (·.brief), rs.filterMap (·.runs), rs.filterMap (·.fair)⟩

private def answersOf (p₀ : Preparation) (m : String) : Except Refusal (Fairness × List Answer) :=
  match p₀ with
  | .error e => .error (.admission e)
  | .ok (plan, fs) => match queries plan, leftOut plan "fairness", leftOut plan "symmetry" with
    | .error e, _, _ | _, .error e, _ | _, _, .error e => .error (.admission e)
    | .ok [], _, _ => .ok (.none, [])
    | .ok qs, .ok fair, .ok symmetry =>
      if !fs.isEmpty then .ok (.none, qs.map (⟨·, .constrained, .none⟩)) else
      if symmetry.isSome then .ok (.none, qs.map (⟨·, .reduced, .none⟩)) else
      match scene plan m with
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)
      | .ok (env, defs, owner) => match declAt env owner with
        | .none => .error (.gap (.name owner))
        | some state => match fairnessOf env defs state fair with
          | .error w => .ok (.none, qs.map (⟨·, .unfair w, .none⟩))
          | .ok f => .ok (f, qs.map (answerTo env defs state))

open FairRefineStatementV11 (Outcome Fairs fairsOf retained leaves)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open RefineStatementV11 (Obligation.brief)

private def description (p₀ : Preparation) (xs₀ : Placement) (rs₀ : Rows) (as₀ : Answers)
    (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (fairs : Fairs) (asked : List (Occurrence × AskedT))
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match p₀, xs₀, rs₀, as₀ with
  | .ok (plan, fs), .ok xs, .ok (x, rs), .ok (_, as) =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (fairs = fairsOf x rs) &&
      decide (asked = as.map (·.brief)) &&
      decide (scope.omitted = retained plan requests (leaves out (xs.map (·.1))) asked fairs.vacant out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _, _ => false

private def pending (xs₀ : Placement) (out : Outcome) : List Request :=
  match xs₀ with
  | .ok xs => leaves out (xs.map (·.1))
  | .error _ => []

open FairMap (labels outcome listings temporal)

private def test (p₀ : Preparation) (xs₀ : Placement) (rs₀ : Rows) (as₀ : Answers)
    (m : String) (c : FairContext) (t : TemporalContext)
    (e : FairMap.Evidence) : Except FairMap.Reason Unit :=
  match labels c t e with
  | some why => .error why
  | none =>
    if description p₀ xs₀ rs₀ as₀ m .Full [] none [(e.binding.slot, .fair)] (listings e) t.standings
        c.program.scope (outcome e) = false then .error .scope
    else if (pending xs₀ (outcome e)).isEmpty = false then .error .pending
    else if c.base.steps.context.constraints.isEmpty = false then .error .filters
    else if c.base.steps.properties.isEmpty = false then .error .steps
    else if c.program.starts.all e.states.has = false then .error .starts
    else if clean c.program e.states e.states = false then .error .closure
    else if opensAll c.whole = false then .error .mappedStart
    else if e.states.every (goodR c.whole e.states) = false then .error .mappedStep
    else if provesF c e.binding.slot e.states e.fair = false then .error .fairProof
    else if e.properties.all (fun p => proves t p.1 e.states p.2) = false then .error .product
    else .ok ()

private def boundMap (rs₀ : Rows) : Except FairMap.Reason RefinementBinding := do
  let .ok (_, rs) := rs₀ | throw .reader
  unless rs.any (fun r => r.fair.isSome) do
    if rs.any (fun r => match r.owed with | .vacant _ => true | _ => false) then throw .vacant
    if rs.any (fun r => match r.owed with | .plain _ => false | _ => true) then throw .unsupported
    throw .noFairRequest
  let [r] := rs | throw .multiple
  return bindingFor r.request

/-- Only a reading that computes the existing binding, temporal answers and
replay can be used here. In particular, no caller selects the map or the clauses. -/
structure Reading (g : Graph) (m : String) where
  binding : RefinementBinding
  context : FairContext
  time : TemporalContext
  verify : FairMap.Evidence → Except FairMap.Reason Unit
  linked : FairMap.binding g m = .ok binding
  loaded : readF g m = .ok context
  answered : ∃ f a, answers g m = .ok (f, a) ∧ time = temporal context f a
  same : ∀ e, verify e = FairMap.replay g m context time e

def read (g : Graph) (m : String) : Except FairMap.Reason (Reading g m) :=
  let p := prepare g m
  let xs := placementOf p g m .finite
  let rs := rowsOf p xs m
  match hb : boundMap rs with
  | .error why => .error why
  | .ok b =>
    match hc : fairOfPlan p xs rs g m with
    | .error _ => .error .reader
    | .ok c =>
      let as₀ := answersOf p m
      match ha : as₀ with
      | .error _ => .error .reader
      | .ok (f, a) =>
        let t := temporal c f a
        .ok ⟨b, c, t, test p xs rs as₀ m c t, hb, hc, ⟨f, a, ha, rfl⟩, fun _ => rfl⟩

def check {g m} (r : Reading g m) (e : FairMap.Evidence) : Except FairMap.Reason Unit :=
  if r.binding = e.binding then r.verify e else .error .binding

/-- Same conclusion as FairMap.check_sound, from its existing replay theorem. -/
theorem check_sound {g m} {r : Reading g m} {e : FairMap.Evidence} (h : check r e = .ok ()) :
    FairMap.binding g m = .ok e.binding ∧
    FairRefineStatementV11.Claim g m .Full [] none [(e.binding.slot, .fair)] (listings e) []
      r.time.standings (outcome e) := by
  unfold check at h
  split at h <;> try contradiction
  rename_i eq
  refine ⟨r.linked.trans (congrArg Except.ok eq), ?_⟩
  rw [r.same] at h
  obtain ⟨f, a, ha, ht⟩ := r.answered
  rw [ht] at h ⊢
  exact FairMap.replay_sound ⟨r.loaded, rfl⟩ ha h

end F0.V11.Compiled.NativeFair
