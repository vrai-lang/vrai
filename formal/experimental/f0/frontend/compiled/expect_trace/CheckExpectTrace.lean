import SourceStatementV11
import V11Replay

/-! State refutations on decoded graphs with one open expectation. The
expectation is neither an invariant to replay nor a test to grade. -/
namespace F0.V11.Compiled

open Surface (Graph)
open SourceDraft (Scope Setting omitted)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

inductive ExpectError where
  | limit | program | filters | pending | noOmission | otherSetting | extraOmissions
  | staleScope | description | emptyTrace | endpoint | wrongSlot | trail
  deriving DecidableEq, Repr

/-- The only success records the omitted expect's canonical index, the
last-state-first witness and the physical slot of a false predicate. -/
inductive ExpectDecision where
  | refused (why : ExpectError)
  | violation (position : Nat) (trace : List V) (slot : Nat)

def expectPosition : List Setting → Except ExpectError Nat
  | [] => .error .noOmission
  | [(key, i)] => if key = "expect" then .ok i else .error .otherSetting
  | _ => .error .extraOmissions

/-- Diagnose only a failed replay. This cannot issue a verdict. -/
def traceError (p : Program) (tr : List V) (slot : Nat) : ExpectError :=
  match tr with
  | [] => .emptyTrace
  | w :: _ =>
    match p.look w with
    | .ok (_, some (.predicateFalse j)) => if j = slot then .trail else .wrongSlot
    | _ => .endpoint

/-- The echo can veto the scope, never supply it. Check coverage against
the actual loaded program before replaying the witness. -/
def checkExpectTrace (g : Graph) (m : String) (limit : Nat) (echo : Scope)
    (tr : List V) (slot : Nat) : ExpectDecision :=
  if tr.length ≤ limit then
    match prepare g m with
    | .error _ => .refused .program
    | .ok (plan, fs) =>
      if fs.isEmpty = true then
        if plan.pending.isEmpty = true then
          match expectPosition (omitted plan) with
          | .error why => .refused why
          | .ok i =>
            if echo.omitted = [("expect", i)] then
              match read g m with
              | .error _ => .refused .program
              | .ok p =>
                if SourceStatementV11.describes g m (.Projected ("expect", i) []) [] p.scope = true then
                  if broken p tr (.predicateFalse slot) = true then .violation i tr slot
                  else .refused (traceError p tr slot)
                else .refused .description
            else .refused .staleScope
        else .refused .pending
      else .refused .filters
  else .refused .limit

theorem checkExpectTrace_sound {g m limit echo tr slot i xs j}
    (ok : checkExpectTrace g m limit echo tr slot = .violation i xs j) :
    SourceStatementV11.Claim g m (.Projected ("expect", i) []) [] []
      (.violation xs (.predicateFalse j)) ∧
    xs = tr ∧ j = slot ∧ xs.length ≤ limit ∧ echo.omitted = [("expect", i)] ∧
    ∃ plan p, prepare g m = .ok (plan, []) ∧ plan.pending = [] ∧
      omitted plan = [("expect", i)] ∧ Bound g m (coverageOf plan) p ∧
      broken p xs (.predicateFalse j) = true := by
  unfold checkExpectTrace at ok
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i plan fs prep
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i pending
  split at ok <;> try contradiction
  rename_i pos selected
  split at ok <;> try contradiction
  rename_i echoed
  split at ok <;> try contradiction
  rename_i p rd
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i replayed
  cases ok
  have nil : fs = [] := List.isEmpty_iff.mp filters
  subst fs
  have clear : plan.pending = [] := List.isEmpty_iff.mp pending
  have b : Bound g m p.scope p := ⟨rd, rfl⟩
  have h := SourceStatementV11.claim (out := .violation tr (.predicateFalse slot))
    desc (violationC_of_violation (violation b replayed))
  have requests : SourceStatementV11.pendingOf g m = [] := by
    simp only [SourceStatementV11.pendingOf, prep, clear]
  rw [requests] at h
  refine ⟨h, rfl, rfl, size, echoed, plan, p, prep, clear, ?_, ⟨rd, ?_⟩, replayed⟩
  all_goals
    simp only [SourceStatementV11.describes, prep, Bool.and_eq_true, decide_eq_true_eq] at desc
  · exact desc.1.1.1.symm
  · exact desc.1.2.symm

/-- Even a different claim for this selection must retain the omission. -/
theorem checkExpectTrace_scope {g m limit echo tr slot i xs j scope ks requests out}
    (ok : checkExpectTrace g m limit echo tr slot = .violation i xs j)
    (other : SourceStatementV11.Claim g m scope ks requests out) :
    scope = .Projected ("expect", i) [] ∧ ks = [] ∧ requests = [] :=
  SourceStatementV11.claim_constraints other (checkExpectTrace_sound ok).1

end F0.V11.Compiled
