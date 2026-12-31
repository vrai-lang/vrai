import BranchStatementV11
import V11BranchCert

/-! One branching occurrence, without omissions. The tree and ranks are
untrusted. Neither finding nor failing to find a path is a decision. -/
namespace F0.V11.Compiled

open Surface (Graph)
open BranchStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

inductive BranchAnswer where
  | holds
  | start (v : V)
  /-- Last state first, as in Failing.path. -/
  | path (tr : List V)

inductive BranchError where
  | limit | program | unsupported | staleOccurrence | description
  | noStart | initialCoverage | closure | refinement | stateFailure | gap
  | predicate | marks | notAllStarts | witness
  deriving DecidableEq, Repr

inductive BranchDecision where
  | refused (why : BranchError)
  | accepted (place : Occurrence) (asked : AskedT) (answer : BranchAnswer)

def branchOutcome (k : Occurrence) : BranchAnswer → Outcome
  | .holds => .holds [] [] [k]
  | .start v => .refuted k (.start v)
  | .path tr => .refuted k (.path tr)

def rankSize : Map Nat → Nat
  | .leaf => 0
  | .node l _ _ r => rankSize l + 1 + rankSize r

def markSize : Marks → Nat
  | .leaf => 1
  | .ranked r x => 1 + rankSize r + markSize x
  | .two l r => 1 + markSize l + markSize r

/-- A strict node budget, not a time or byte bound. -/
def branchSize (t : Tree) (x : Marks) (a : BranchAnswer) : Nat :=
  t.count + markSize x + match a with
    | .holds => 0
    | .start _ => 1
    | .path tr => tr.length

def branchTest (c : BranchContext) (k : Occurrence) (t : Tree) (x : Marks) : BranchAnswer → Bool
  | .holds => provesW c k t x
  | .start v => failsW c k t x (.start v)
  | .path tr => failsW c k t x (.path tr)

/-- Diagnose a failed Clean check only. -/
def treeError (p : Program) (t : Tree) : BranchError :=
  if !t.every (fun v => match p.look v with | .gap _ => false | _ => true) then .gap
  else if !t.every (fun v => match p.look v with | .ok (_, none) => true | _ => false) then .stateFailure
  else .closure

def branchError (c : BranchContext) (j : JudgedW) (t : Tree) (x : Marks) (a : BranchAnswer) : BranchError :=
  if !t.every j.answered then .predicate
  else if !c.decided j t x then .marks
  else match a with
    | .holds => .notAllStarts
    | _ => .witness

/-- Both answers must cover every initial state and every raw successor.
provesW and failsW each check predicate definedness and ranks on the whole tree. -/
def replayBranch (c : BranchContext) (j : JudgedW) (t : Tree) (x : Marks) (a : BranchAnswer) :
    Except BranchError Unit :=
  if c.base.starts.isEmpty then .error .noStart
  else if !c.older.older.refined.steps.context.constraints.isEmpty then .error .unsupported
  else if !c.older.older.refined.steps.properties.isEmpty then .error .unsupported
  else if !c.base.starts.all t.has then .error .initialCoverage
  else if !clean c.base t t then .error (treeError c.base t)
  else if !opensAll c.older.older.refined then .error .refinement
  else if !t.every (goodR c.older.older.refined t) then .error .refinement
  else if branchTest c j.at_ t x a then .ok ()
  else .error (branchError c j t x a)

theorem replayBranch_sound {g m} {c : BranchContext} {j t x a} (bound : BoundW g m c.base.scope c)
    (ok : replayBranch c j t x a = .ok ()) :
    BranchStatementV11.Verdict g m c.base.scope (branchOutcome j.at_ a) := by
  unfold replayBranch at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i duties
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i body
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i refines
  split at ok <;> try contradiction
  rename_i tested
  simp only [Bool.not_eq_true', Bool.not_eq_false] at filters duties starts body first refines
  have safe := closedP (boundP_of_boundW bound)
    ⟨List.isEmpty_iff.mp filters, List.isEmpty_iff.mp duties⟩ starts body first refines
  cases a with
  | holds => exact holdsW (k := j.at_) (x := x) bound ((safeW_nil bound).mpr safe) starts body tested
  | start v => exact violationW (k := j.at_) (x := x) (e := .start v) bound safe starts body tested
  | path tr => exact violationW (k := j.at_) (x := x) (e := .path tr) bound safe starts body tested

def singleBranch (c : BranchContext) : Option (JudgedW × AskedT) :=
  match c.judged, c.older.older.standings with
  | [j], [(k, asked)] => if k = j.at_ then some (j, asked) else none
  | _, _ => none

/-- The selected place is only an echo. The reader supplies the actual
place, the older standing and the base coverage. Require the source to
describe precisely this full projection, including the absent step list. -/
def checkBranch (g : Graph) (m : String) (limit : Nat) (echo : Occurrence) (t : Tree) (x : Marks)
    (a : BranchAnswer) : BranchDecision :=
  if branchSize t x a ≥ limit then .refused .limit
  else match readW g m with
    | .error _ => .refused .program
    | .ok c => match singleBranch c with
      | none => .refused .unsupported
      | some (j, asked) =>
        if echo = j.at_ then
          match replayBranch c j t x a with
          | .error why => .refused why
          | .ok () =>
            if BranchStatementV11.describes g m .Full [] none [] [(j.at_, asked)] [] [j.at_]
                c.base.scope (branchOutcome j.at_ a) then .accepted j.at_ asked a
            else .refused .description
        else .refused .staleOccurrence

/-- Acceptance gives the existing full claim for the same graph, model,
occurrence and witness, and a replay on the source reader's coverage. -/
theorem checkBranch_sound {g m limit echo t x a k asked result}
    (ok : checkBranch g m limit echo t x a = .accepted k asked result) :
    BranchStatementV11.Claim g m .Full [] none [] [] [(k, asked)] [] [k] (branchOutcome k result) ∧
    echo = k ∧ result = a ∧ branchSize t x a < limit ∧
    ∃ (c : BranchContext) (j : JudgedW), BoundW g m c.base.scope c ∧ singleBranch c = some (j, asked) ∧
      j.at_ = k ∧ replayBranch c j t x a = .ok () := by
  unfold checkBranch at ok
  split at ok <;> try contradiction
  rename_i small
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  rename_i j old selected
  split at ok <;> try contradiction
  rename_i same
  split at ok <;> try contradiction
  rename_i replayed
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  have h := BranchStatementV11.claim desc (replayBranch_sound bound replayed)
  rw [(BranchStatementV11.recover_full h).2] at h
  exact ⟨h, same, rfl, Nat.lt_of_not_ge small, c, j, bound, selected, rfl, replayed⟩

/-- Even with different evidence and budgets the same occurrence cannot
both hold and have a refuting start or path. -/
theorem checkBranch_exclusive {g m n n' echo echo' t t' x x' a k old old'}
    (yes : checkBranch g m n echo t x .holds = .accepted k old .holds)
    (other : checkBranch g m n' echo' t' x' a = .accepted k old' a) : a = .holds := by
  have holds := (checkBranch_sound yes).1
  have second := (checkBranch_sound other).1
  simp only [branchOutcome] at holds
  cases a with
  | holds => rfl
  | start v =>
    simp only [branchOutcome] at second
    exact False.elim (BranchStatementV11.claim_exclusive holds List.mem_cons_self second)
  | path tr =>
    simp only [branchOutcome] at second
    exact False.elim (BranchStatementV11.claim_exclusive holds List.mem_cons_self second)

end F0.V11.Compiled
