import CheckStep

/-! Experimental replay on a decoded graph. An explicit empty step list
is a source setting. It is distinct from the absence of that setting.
The only unanswered setting is expect. No grade is inferred. -/
namespace F0.V11.Compiled

open Surface (Graph)
open SourceDraft (Setting Scope)

structure EmptyProposal where
  rules : Option Listing
  omitted : List Setting
  evidence : StepEvidence

inductive EmptyError where
  | program | filters | pending | missing | nonempty | staleListing | noStart
  | projection | staleScope | safe | edge | limit | description
  | replay (why : StepError)
  deriving DecidableEq, Repr

/-- Both positions are read from the graph. The trace is last state first. -/
structure EmptyReply where private mk ::
  stepPosition : Nat
  expectPosition : Nat
  trace : List V
  slot : Nat

def EmptyReply.rules (o : EmptyReply) : Listing := ⟨o.stepPosition, []⟩

def EmptyReply.scope (o : EmptyReply) : Scope := .Projected ("expect", o.expectPosition) []

def EmptyReply.outcome (o : EmptyReply) : StepStatementV11.Outcome :=
  .violation o.trace (.predicateFalse o.slot)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def checkEmptyStep (g : Graph) (m : String) (limit : Nat) (p : EmptyProposal) :
    Except EmptyError EmptyReply :=
  match prepare g m with
  | .error _ => .error .program
  | .ok (plan, fs) =>
    if fs.isEmpty = true then
      if plan.pending.isEmpty = true then
        match readS g m with
        | .error _ => .error .program
        | .ok s =>
          match s.setting with
          | none => .error .missing
          | some l =>
            if l.names = [] then
              if p.rules = some ⟨l.position, []⟩ then
                if s.context.base.starts = [] then .error .noStart else
                match StepStatementV11.uncovered plan with
                | [("expect", i)] =>
                  if p.omitted = [("expect", i)] then
                    match p.evidence with
                    | .tree .. => .error .safe
                    | .edge .. => .error .edge
                    | .state tr slot =>
                      if tr.length ≤ min limit 10000 then
                        match replayStep s (.state tr slot) with
                        | .error why => .error (.replay why)
                        | .ok _ =>
                          if StepStatementV11.describes g m (.Projected ("expect", i) [])
                              [] (some ⟨l.position, []⟩) s.context.base.scope = true then
                            .ok ⟨l.position, i, tr, slot⟩
                          else .error .description
                      else .error .limit
                  else .error .staleScope
                | _ => .error .projection
              else .error .staleListing
            else .error .nonempty
      else .error .pending
    else .error .filters

theorem checkEmptyStep_sound {g m limit p o} (ok : checkEmptyStep g m limit p = .ok o) :
    StepStatementV11.Claim g m (.Projected ("expect", o.expectPosition) [])
      [] (some ⟨o.stepPosition, []⟩) [] (.violation o.trace (.predicateFalse o.slot)) ∧
    p.rules = some o.rules ∧ p.omitted = o.scope.omitted ∧
    p.evidence = .state o.trace o.slot ∧ o.trace.length ≤ min limit 10000 ∧
    ∃ s, readS g m = .ok s ∧ s.setting = some o.rules ∧ s.context.base.starts ≠ [] ∧
      replayStep s p.evidence = .ok o.outcome := by
  unfold checkEmptyStep at ok
  split at ok <;> try contradiction
  rename_i plan fs prep
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i pending
  split at ok <;> try contradiction
  rename_i s rd
  split at ok <;> try contradiction
  rename_i l setting
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i echo
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i omitted
  split at ok <;> try contradiction
  rename_i tr slot evidence
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i result replayed
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  have actual : result = .violation tr (.predicateFalse slot) := by
    simp only [replayStep] at replayed
    split at replayed <;> try contradiction
    split at replayed <;> try contradiction
    exact (Except.ok.inj replayed).symm
  subst result
  have nil : fs = [] := List.isEmpty_iff.mp filters
  subst fs
  have plain : s.context.constraints = [] :=
    List.map_eq_nil_iff.mp (attached prep (readS_context rd)).1
  have bound : BoundS g m s.context.base.scope s := ⟨rd, rfl⟩
  have claim := StepStatementV11.claim desc (replayStep_sound bound plain replayed)
  have clear : SourceStatementV11.pendingOf g m = [] := by
    simp only [SourceStatementV11.pendingOf, prep, List.isEmpty_iff.mp pending]
  rw [clear] at claim
  refine ⟨claim, echo, omitted, evidence, size, s, rd,
    (StepStatementV11.claim_steps claim rd).1.symm, starts, ?_⟩
  rw [evidence]
  exact replayed

end F0.V11.Compiled
