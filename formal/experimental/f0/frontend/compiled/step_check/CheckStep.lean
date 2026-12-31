import StepStatementV11
import V11StepCert

/-! Step checking on a decoded graph. Neither export nor evidence production
is a premise. Only a refutation may leave a single expectation out. -/
namespace F0.V11.Compiled

open Surface (Graph)
open SourceDraft (Scope Setting)
open StepStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

inductive StepEvidence where
  /-- In-order rows of raw successors, including repeats and back edges. -/
  | tree (cover : Tree) (rows : List (List V))
  /-- Both traces are last state first. Only false duties are reportable. -/
  | state (trace : List V) (slot : Nat)
  | edge (trace : List V) (slot : Nat)

inductive StepError where
  | program | filters | pending | noRules | staleListing | noStart | description | projection
  | limit | initialCoverage | closure | successors | unheld
  | priorStep | stateFailure | endpoint | unsettled | stepFault | stepGap | stepFailure
  deriving DecidableEq, Repr

inductive StepDecision where
  | refused (why : StepError)
  | accepted (scope : Scope) (rules : Listing) (out : Outcome)

/-- A redundant receipt only. Clean and Held each inspect the program
directly, independently of these rows. -/
def successorRows (p : Program) : Tree → List (List V) → List (List V)
  | .leaf, tail => tail
  | .node l v r, tail => successorRows p l (legal.steps p v :: successorRows p r tail)

def edgeError (s : StepContext) : List V → StepError
  | w :: v :: before =>
    if !s.quietly (v :: before) then .priorStep
    else if !mem w (legal.steps s.context.base v) then .endpoint
    else if !settles s.context ⟨v, w⟩ then .unsettled
    else match s.judge ⟨v, w⟩ with
      | .ok (some (.stepPropertyFault _)) | .fault => .stepFault
      | .gap _ => .stepGap
      | _ => .stepFailure
  | _ => .endpoint

def replayStep (s : StepContext) : StepEvidence → Except StepError Outcome
  | .tree t rows =>
    if s.context.base.starts.all t.has = true then
      if clean s.context.base t t = true then
        if successorRows s.context.base t [] = rows then
          if t.every s.heldAt = true then .ok .safe else .error .unheld
        else .error .successors
      else .error .closure
    else .error .initialCoverage
  | .state tr i =>
    -- The target's state duties precede its incoming step. Earlier edges must pass.
    if s.quietly tr.tail = true then
      if brokenC s.context tr (.predicateFalse i) = true then .ok (.violation tr (.predicateFalse i))
      else .error .stateFailure
    else .error .priorStep
  | .edge tr i =>
    if brokenS s tr (.stepPropertyFalse i) = true then .ok (.stepViolation tr (.stepPropertyFalse i))
    else .error (edgeError s tr)

theorem replayStep_sound {g m cov s e out} (bound : BoundS g m cov s)
    (plain : s.context.constraints = []) (ok : replayStep s e = .ok out) :
    StepStatementV11.Verdict g m cov out := by
  cases e with
  | tree t rows =>
    simp only [replayStep] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i body
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i held
    cases ok
    have rd := readS_context bound.1
    have empty : s.context = ⟨s.context.base, []⟩ := by rw [← plain]
    have b : Bound g m cov s.context.base :=
      ⟨read_plain.mp (rd.trans (congrArg Except.ok empty)), bound.2⟩
    exact safeS bound (safeC_of_safe (safe b first body)) (inside first body) held
  | state tr i =>
    simp only [replayStep] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i bad
    cases ok
    exact violationC (boundC_of_boundS bound) bad
  | edge tr i =>
    simp only [replayStep] at ok
    split at ok <;> try contradiction
    rename_i bad
    cases ok
    exact violationS bound bad

def stepScope (xs : List Setting) (out : Outcome) : Option Scope :=
  match xs with
  | [] => some .Full
  | [(key, i)] =>
    if key = "expect" then
      match out with
      | .safe => none
      | _ => some (.Projected ("expect", i) [])
    else none
  | _ => none

theorem stepScope_sound {xs out scope} (ok : stepScope xs out = some scope) :
    scope = .Full ∨ ∃ i, scope = .Projected ("expect", i) [] ∧ out ≠ .safe := by
  unfold stepScope at ok
  split at ok
  · exact .inl (Option.some.inj ok).symm
  · split at ok <;> try contradiction
    cases out <;> cases ok <;> exact .inr ⟨_, rfl, by intro eq; cases eq⟩
  · contradiction

def evidenceSize : StepEvidence → Nat
  | .tree t _ => t.count
  | .state tr _ | .edge tr _ => tr.length

/-- The limit counts supplied states. The echoed label can only veto a
result. The source supplies every method, its position and the coverage. -/
def checkStep (g : Graph) (m : String) (limit : Nat) (echo : Listing) (e : StepEvidence) :
    StepDecision :=
  if evidenceSize e ≤ limit then
    match prepare g m with
    | .error _ => .refused .program
    | .ok (plan, fs) =>
      if fs.isEmpty = true then
        if plan.pending.isEmpty = true then
          match readS g m with
          | .error _ => .refused .program
          | .ok s =>
            match s.setting with
            | none => .refused .noRules
            | some l =>
              if l.names = [] then .refused .noRules else
              if s.context.base.starts = [] then .refused .noStart else
              if echo = l then
                match replayStep s e with
                | .error why => .refused why
                | .ok out =>
                  match stepScope (StepStatementV11.uncovered plan) out with
                  | none => .refused .projection
                  | some scope =>
                    if StepStatementV11.describes g m scope [] (some l) s.context.base.scope = true
                    then .accepted scope l out else .refused .description
              else .refused .staleListing
        else .refused .pending
      else .refused .filters
  else .refused .limit

theorem checkStep_sound {g m limit echo e scope l out}
    (ok : checkStep g m limit echo e = .accepted scope l out) :
    StepStatementV11.Claim g m scope [] (some l) [] out ∧
    (scope = .Full ∨ ∃ i, scope = .Projected ("expect", i) [] ∧ out ≠ .safe) ∧
    echo = l ∧ l.names ≠ [] ∧ evidenceSize e ≤ limit ∧
    ∃ plan s, prepare g m = .ok (plan, []) ∧ BoundS g m (coverageOf plan) s ∧
      s.context.base.starts ≠ [] ∧ s.setting = some l ∧
      s.properties.map (·.name) = l.names ∧ replayStep s e = .ok out := by
  unfold checkStep at ok
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i plan fs prep
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i pending
  split at ok <;> try contradiction
  rename_i s rd
  split at ok <;> try contradiction
  rename_i rules setting
  split at ok <;> try contradiction
  rename_i names
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i echoed
  split at ok <;> try contradiction
  rename_i result replayed
  split at ok <;> try contradiction
  rename_i sc allowed
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  have nil : fs = [] := List.isEmpty_iff.mp filters
  subst fs
  have plain : s.context.constraints = [] :=
    List.map_eq_nil_iff.mp (attached prep (readS_context rd)).1
  have b : BoundS g m s.context.base.scope s := ⟨rd, rfl⟩
  have h := StepStatementV11.claim desc (replayStep_sound b plain replayed)
  have clear : SourceStatementV11.pendingOf g m = [] := by
    simp only [SourceStatementV11.pendingOf, prep, List.isEmpty_iff.mp pending]
  rw [clear] at h
  have listingEq := StepStatementV11.claim_steps h rd
  refine ⟨h, stepScope_sound allowed, echoed, names, size, plan, s, prep, ⟨rd, ?_⟩,
    starts, listingEq.1.symm, listingEq.2, replayed⟩
  simp only [StepStatementV11.describes, prep, Bool.and_eq_true, decide_eq_true_eq] at desc
  exact desc.1.2.symm

theorem checkStep_exclusive {g m n n' a b e e' scope scope' l l' out}
    (yes : checkStep g m n a e = .accepted scope l .safe)
    (other : checkStep g m n' b e' = .accepted scope' l' out) : out = .safe :=
  StepStatementV11.claim_exclusive (checkStep_sound yes).1 (checkStep_sound other).1

end F0.V11.Compiled
