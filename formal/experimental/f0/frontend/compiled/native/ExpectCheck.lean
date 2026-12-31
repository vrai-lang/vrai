import CheckFamilyBytes

/-! Only existing statements, on the original graph. The expectation is
    an omission at its canonical slot, never a predicate or a grade. -/
namespace F0.V11.Compiled.Expect
open Surface (Graph)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def scope (i : Nat) : SourceDraft.Scope := .Projected ("expect", i) []

inductive Reading (g : Graph) (m : String) where
  | plain (i : Nat) (p : Program) (rd : read g m = .ok p)
  | time (i : Nat) (c : TemporalContext) (rd : readT g m = .ok c)
      (k : Occurrence) (parts : List Part) (labels : List Family.Label)

def Reading.version {g m} : Reading g m → Nat
  | .plain .. => 1
  | .time .. => 3

def familyPlan (c : TemporalContext) (k : Occurrence) (ls : List Family.Label) :
    Family.FamilyPlan := ⟨.temporal c, ls, k⟩

-- Absence continues through the existing dispatch. Once selected there
-- is no retry, even if an unrelated omission precedes the expectation.
def selected (g : Graph) (m : String) : Bool :=
  match prepare g m with
  | .ok (p, _) => (SourceDraft.omitted p).any (·.1 == "expect")
  | _ => false

def derive (g : Graph) (m : String) : Except Reason (Reading g m) := do
  let .ok (plan, []) := prepare g m | throw (.unsupported "expect filters or admission")
  unless plan.pending.isEmpty do throw (.unsupported "pending requests")
  let xs := SourceDraft.omitted plan
  let [(_, i)] := xs.filter (·.1 == "expect") | throw (.unsupported "expect omission")
  if xs.length == 1 then
    match rd : read g m with
    | .error (.stop .emptyStart) => throw (.unsupported "no starts")
    | .error _ => throw (.unsupported "program")
    | .ok p =>
      if p.starts.isEmpty then throw (.unsupported "no starts")
      return .plain i p rd
  unless xs.all (fun x => ["expect", "properties", "fairness"].contains x.1) do
    throw (.unsupported "additional omission")
  match rd : readT g m with
  | .error _ => throw (.unsupported "temporal reader")
  | .ok c =>
    let some (k, ps) := Temporal.single c.standings | throw (.unsupported "single time property")
    unless Temporal.withinLimit c k do throw (.exhausted "product limit")
    let .ok (_, items) := SourceSem.entryItems plan.canonical | throw (.unsupported "unit")
    let .ok model := SourceSem.selectModel m items | throw (.unsupported "model")
    let labels := model.entries.zipIdx.map Family.labelOf
    return .time i c rd k ps (labels.filter (·.key != "expect"))

inductive Result where
  | state (out : Verdict)
  | holds
  | refuted (l : Loop V)

def Result.positive : Result → Bool
  | .state (.safe _) | .holds => true
  | _ => false

inductive Supports {g m} : Reading g m → Result → Prop where
  | state {i} {p : Program} {rd} {v : Verdict}
      (claim : SourceStatementV11.Claim g m (scope i) [] [] v.outcome)
      (exactResult : match v with
        | .safe n => ∃ t : Tree, n = t.count ∧ p.starts.all t.has = true ∧ Clean p t t
        | .violation duty f tr => duty = failedDuty p f ∧ duty ∈ dutiesOf p ∧
            p.Violation tr.reverse f) :
      Supports (.plain i p rd) (.state v)
  | holds {i c rd k ps ls}
      (claim : TemporalStatementV11.Claim g m (scope i) [] none [] []
        [(k, .selected ps)] (.holds [k])) : Supports (.time i c rd k ps ls) .holds
  | refuted {i c rd k ps ls l}
      (claim : TemporalStatementV11.Claim g m (scope i) [] none [] []
        [(k, .selected ps)] (.refuted k l)) : Supports (.time i c rd k ps ls) (.refuted l)

abbrev Verified {g m} (d : Reading g m) := { x : Result // Supports d x }

private def plain {g m} (lim : Limits) (i : Nat) (p : Program) (rd : read g m = .ok p)
    (bytes : ByteArray) : Except Reason (Verified (.plain i p rd)) := do
  Wire.checkLimits lim bytes
  let some e := decodeEvidence bytes | throw (.invalid "proposal encoding")
  if desc : SourceStatementV11.describes g m (scope i) [] p.scope = true then
    if pending : (SourceStatementV11.pendingOf g m).isEmpty = true then
      have b : Bound g m p.scope p := ⟨rd, rfl⟩
      match e with
      | .tree t =>
        if t.count > lim.maxStates then throw (.exhausted "states")
        if starts : p.starts.all t.has = true then
          if body : clean p t t = true then
            return ⟨.state (.safe t.count), .state (by
              have h := SourceStatementV11.claim (out := .safe) desc
                (safeC_of_safe (safe b starts body))
              rw [List.isEmpty_iff.mp pending] at h
              exact h) ⟨t, rfl, starts, body⟩⟩
          else throw (.invalid "unclean tree")
        else throw (.invalid "initial coverage")
      | .trail tr f =>
        if tr.length > lim.maxStates || tr.length > lim.maxSteps + 1 then
          throw (.exhausted "trail")
        unless beginsAtStart p tr do throw (.invalid "trail start")
        if listed : failedDuty p f ∈ dutiesOf p then
          if bad : broken p tr f = true then
            return ⟨.state (.violation (failedDuty p f) f tr.reverse), .state (by
              have h := SourceStatementV11.claim (out := .violation tr f) desc
                (violationC_of_violation (violation b bad))
              rw [List.isEmpty_iff.mp pending] at h
              simp only [Verdict.outcome, List.reverse_reverse]
              exact h) ⟨rfl, listed, by simpa only [List.reverse_reverse] using broken_sound bad⟩⟩
          else throw (.invalid "failure or edge")
        else throw (.invalid "failure slot")
    else throw (.unsupported "pending requests")
  else throw (.unsupported "expect description")

private def time {g} (r : RequestBytes) (i : Nat) (c : TemporalContext)
    (rd : readT g r.model = .ok c) (k : Occurrence) (ps : List Part)
    (ls : List Family.Label) (bytes : ByteArray) :
    Except Reason (Verified (.time i c rd k ps ls)) := do
  let e ← (Family.Read.decode r (familyPlan c k ls) bytes).mapError Family.readReason
  if free : (c.refined.steps.context.constraints.isEmpty && c.refined.steps.properties.isEmpty &&
      c.refined.refined.isEmpty && !c.base.starts.isEmpty) = true then
    have b : BoundT g r.model c.base.scope c := ⟨rd, rfl⟩
    match e with
    | .proof t p =>
      if desc : TemporalStatementV11.describes g r.model (scope i) [] none [] [(k, .selected ps)]
          c.base.scope (.holds [k]) = true then
        if clear : (TemporalStatementV11.pendingOf g r.model (.holds [k])).isEmpty = true then
          if starts : c.base.starts.all t.has = true then
            if body : clean c.base t t = true then
              if refs : (opensAll c.refined && t.every (goodR c.refined t)) = true then
                if ok : proves c k t p = true then
                  return ⟨.holds, .holds (by
                    simp only [Bool.and_eq_true, List.isEmpty_iff] at free refs
                    have h := TemporalStatementV11.claim desc
                      (closedT b free.1.1 starts body refs.1 refs.2 ok)
                    rw [List.isEmpty_iff.mp clear] at h
                    exact h)⟩
                else throw (.invalid "product")
              else throw (.invalid "refinement")
            else throw (.invalid "closure")
          else throw (.invalid "initial coverage")
        else throw (.unsupported "pending requests")
      else throw (.unsupported "time description")
    | .loop l =>
      if desc : TemporalStatementV11.describes g r.model (scope i) [] none [] [(k, .selected ps)]
          c.base.scope (.refuted k l) = true then
        if clear : (TemporalStatementV11.pendingOf g r.model (.refuted k l)).isEmpty = true then
          if bad : brokenT c k l = true then
            return ⟨.refuted l, .refuted (by
              have h := TemporalStatementV11.claim desc (violationT b bad)
              rw [List.isEmpty_iff.mp clear] at h
              exact h)⟩
          else throw (.invalid (Temporal.loopFailure c k l))
        else throw (.unsupported "pending requests")
      else throw (.unsupported "time description")
    | _ => throw (.invalid "wrong family")
  else throw (.unsupported "base duties")

structure Checked (r : RequestBytes) (g : Graph) where
  reading : Reading g r.model
  selectedReading : derive g r.model = .ok reading
  version : reading.version = r.schemaVersion
  result : Verified reading

private def replay {g} (r : RequestBytes) (bytes : ByteArray) :
    (d : Reading g r.model) → Except Reason (Verified d)
  | .plain i p rd => plain r.limits i p rd bytes
  | .time i c rd k ps ls => time r i c rd k ps ls bytes

def check (r : RequestBytes) (g : Graph) (bytes : ByteArray) : Except Reason (Checked r g) := do
  unless matchesGraph r g do throw (.invalid "graph identity")
  if bytes.size > Family.cap r.limits then throw (.exhausted "proposal bytes")
  match h : derive g r.model with
  | .error why => throw why
  | .ok d =>
    if v : d.version = r.schemaVersion then
      let answer ← replay r bytes d
      return ⟨d, h, v, answer⟩
    else throw (.unsupported "wrong version")

theorem check_sound {spec r g bytes o} (faithful : FaithfulExport spec r g)
    (_ : check r g bytes = .ok o) :
    FaithfulExport spec r g ∧ derive g r.model = .ok o.reading ∧
      o.reading.version = r.schemaVersion ∧ Supports o.reading o.result.val :=
  ⟨faithful, o.selectedReading, o.version, o.result.property⟩

private theorem stateSign {g m i} {x y : Verdict}
    (a : SourceStatementV11.Claim g m (scope i) [] [] x.outcome)
    (b : SourceStatementV11.Claim g m (scope i) [] [] y.outcome)
    (ok : (Result.state x).positive = true) : (Result.state y).positive = true := by
  cases x with
  | violation => cases ok
  | safe =>
    cases y with
    | safe => rfl
    | violation => exact False.elim (SourceStatementV11.claim_exclusive a b)

private theorem sameSign {g m} {d : Reading g m} {a b}
    (left : Supports d a) (right : Supports d b) (yes : a.positive = true) :
    b.positive = true := by
  cases left with
  | state h _ =>
    cases right with
    | state other _ =>
      exact stateSign h other yes
  | holds h =>
    cases right with
    | holds => rfl
    | refuted no => exact False.elim (TemporalStatementV11.claim_exclusive h List.mem_cons_self no)
  | refuted => cases yes

theorem check_exclusive {spec r g g' a b x y}
    (left : FaithfulExport spec r g) (right : FaithfulExport spec r g')
    (_ : check r g a = .ok x) (_ : check r g' b = .ok y) :
    x.result.val.positive = y.result.val.positive := by
  have eq : g = g' := Option.some.inj (left.2.1.symm.trans right.2.1)
  subst g'
  have same := Except.ok.inj (x.selectedReading.symm.trans y.selectedReading)
  have hx : Supports y.reading x.result.val := same ▸ x.result.property
  have hy := y.result.property
  exact Bool.eq_iff_iff.mpr ⟨sameSign hx hy, sameSign hy hx⟩

end F0.V11.Compiled.Expect
