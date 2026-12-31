import CheckStep

/-! Experimental typed entrance for a single resolved step request. The transport
binds the request id to its snapshot and decodes the graph. No claim here about
parsing, the expectation grade, or the cost of producing the evidence. -/
namespace F0.V11.Compiled

open Surface (Graph)
open SourceDraft (Setting)
open StepStatementV11 (Outcome)

structure StepRequest where
  requestId : String
  entry : String
  files : List String
  model : String
  maxStates : Nat
  maxSteps : Nat
  deriving DecidableEq

/-- The echoes can veto replay. They never select a model, scope or method. -/
structure StepProposal where
  echo : StepRequest
  rules : Listing
  omitted : List Setting
  evidence : StepEvidence

inductive StepBindError where
  | request | graph | steps | scope
  | replay (why : StepError)
  deriving DecidableEq, Repr

/-- Keep the actual tree and successor rows for safety, or the exact trace
and physical slot for failure. Outcome uses the statement's last-first order
and distinguishes a failed state from a failed incoming step. -/
structure StepReply where private mk ::
  request : StepRequest
  scope : SourceDraft.Scope
  rules : Listing
  outcome : Outcome
  evidence : StepEvidence

def StepRequest.matchesGraph (r : StepRequest) (g : Graph) : Bool :=
  !r.requestId.isEmpty && r.entry == g.entry && r.files == g.files.map (·.path) &&
    r.files.contains r.entry && g.models.contains r.model && g.lowered.lookup r.model == some none

/-- Count raw successor occurrences including every return to a known state. -/
def StepEvidence.edges : StepEvidence → Nat
  | .tree _ rows => rows.foldl (fun n row => n + row.length) 0
  | .state tr _ | .edge tr _ => tr.length - 1

def checkStepBind (r : StepRequest) (g : Graph) (p : StepProposal) :
    Except StepBindError StepReply :=
  if p.echo = r then
    if r.matchesGraph g = true then
      if p.evidence.edges ≤ min r.maxSteps 10000 then
        match checkStep g r.model (min r.maxStates 10000) p.rules p.evidence with
        | .refused why => .error (.replay why)
        | .accepted scope rules out =>
          if p.omitted = scope.omitted then .ok ⟨r, scope, rules, out, p.evidence⟩
          else .error .scope
      else .error .steps
    else .error .graph
  else .error .request

/-- Physical slots in state and step failures are separate namespaces. -/
def StepEvidence.Records : StepEvidence → Outcome → Prop
  | .tree .., out => out = .safe
  | .state tr i, out => out = .violation tr (.predicateFalse i)
  | .edge tr i, out => out = .stepViolation tr (.stepPropertyFalse i)

structure StepBinding (r : StepRequest) (g : Graph) (p : StepProposal) (o : StepReply) : Prop where
  request : o.request = r ∧ p.echo = r ∧ r.matchesGraph g = true
  evidence : o.evidence = p.evidence
  witness : o.evidence.Records o.outcome
  limits : evidenceSize o.evidence ≤ min r.maxStates 10000 ∧ o.evidence.edges ≤ min r.maxSteps 10000
  labels : p.rules = o.rules ∧ o.rules.names ≠ [] ∧ p.omitted = o.scope.omitted
  coverage : o.scope = .Full ∨ ∃ i, o.scope = .Projected ("expect", i) [] ∧ o.outcome ≠ .safe
  replayed : ∃ plan s, prepare g r.model = .ok (plan, []) ∧ BoundS g r.model (coverageOf plan) s ∧
    s.context.base.starts ≠ [] ∧ s.setting = some o.rules ∧
    s.properties.map (·.name) = o.rules.names ∧ replayStep s o.evidence = .ok o.outcome
  claim : StepStatementV11.Claim g r.model o.scope [] (some o.rules) [] o.outcome

theorem checkStepBind_sound {r g p o} (ok : checkStepBind r g p = .ok o) :
    StepBinding r g p o := by
  unfold checkStepBind at ok
  split at ok <;> try contradiction
  rename_i echo
  split at ok <;> try contradiction
  rename_i graph
  split at ok <;> try contradiction
  rename_i edges
  split at ok <;> try contradiction
  rename_i scope rules out checked
  split at ok <;> try contradiction
  rename_i omissions
  cases ok
  obtain ⟨claim, cov, listing, names, size, replay⟩ := checkStep_sound checked
  refine ⟨⟨rfl, echo, graph⟩, rfl, ?_, ⟨size, edges⟩, ⟨listing, names, omissions⟩, cov, replay, claim⟩
  obtain ⟨_, _, _, _, _, _, _, run⟩ := replay
  change p.evidence.Records out
  generalize p.evidence = e at run ⊢
  cases e <;> simp only [replayStep] at run
  all_goals
    repeat' first | contradiction | (cases run; rfl) | split at run

/-- Independent proposals for this request on the same decoded graph cannot
establish opposite answers, even if the proposals describe different scopes. -/
theorem checkStepBind_exclusive {r g p q a b}
    (left : checkStepBind r g p = .ok a) (right : checkStepBind r g q = .ok b) :
    a.outcome = .safe ↔ b.outcome = .safe := by
  have ha := (checkStepBind_sound left).claim
  have hb := (checkStepBind_sound right).claim
  constructor
  · intro yes
    rw [yes] at ha
    exact StepStatementV11.claim_exclusive ha hb
  · intro yes
    rw [yes] at hb
    exact StepStatementV11.claim_exclusive hb ha

end F0.V11.Compiled
