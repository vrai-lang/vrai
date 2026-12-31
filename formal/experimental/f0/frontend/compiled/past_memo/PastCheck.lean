import PastStatementV11
import V11PastCert

/-! A single history or deadline, with no fairness or other open duties.
Only the controls import the decoder and construct candidate certificates. -/

namespace F0.V11.Compiled.PastMemo
open PastStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

inductive Evidence where
  | tree (states : Tree) (cert : Kept)
  | loop (lasso : Loop V) (miss : Miss)

inductive Reason where
  | limit | source | fairness | unsupported | occurrence | description
  | starts | closure | opening | refinement | history | deadline
  | wrongKind | edge | continuation | noMiss | atomFault | atomGap
  deriving DecidableEq, Repr

def result (k : Occurrence) : Evidence → Outcome
  | .tree .. => .holds [] [k]
  | .loop l _ => .refuted k l

/-- Diagnostics after rejection only. Never use the default Boolean for an unanswered atom. -/
def atomReason (j : JudgedP) (every : (V → Bool) → Bool) (fallback : Reason) : Reason :=
  if every j.answered then fallback
  else if every (fun v => j.form.atoms.all fun i =>
    match j.truth i v with | .fault => false | _ => true) then .atomGap
  else .atomFault

def rejection (c : PastContext) (k : Occurrence) : Evidence → Reason
  | .tree t x =>
    match c.at_ k with
    | none => .occurrence
    | some j => atomReason j t.every <| match j.form, x with
      | .always _, .past _ => .history
      | .within .., .due _ => .deadline
      | _, _ => .wrongKind
  | .loop l _ =>
    if !l.steps.states.all (fun e => c.base.goes e.1 e.2) then .edge
    else match c.at_ k with
    | none => .occurrence
    | some j => atomReason j l.states.all <| match j.form with
      | .within .. => if goesOn c.base l then .noMiss else .continuation
      | .always _ => .noMiss

/-- A positive certificate must cover the product of states and histories (or
supply decreasing deadline ranks). A negative one needs only the actual run.
In particular it cannot supply the history at the point of failure. -/
def replay (c : PastContext) (k : Occurrence) : Evidence → Option Reason
  | .tree t x =>
    if c.base.starts.all t.has = true then
      if clean c.base t t = true then
        if opensAll c.older.refined = true then
          if t.every (goodR c.older.refined t) = true then
            if provesP c k t x = true then none else some (rejection c k (.tree t x))
          else some .refinement
        else some .opening
      else some .closure
    else some .starts
  | .loop l x =>
    if brokenP c k l x = true then none else some (rejection c k (.loop l x))

theorem replay_sound {g m cov c k e} (b : BoundP g m cov c)
    (free : c.older.refined.steps.context.constraints = [] ∧ c.older.refined.steps.properties = [])
    (ok : replay c k e = none) : PastStatementV11.Verdict g m cov (result k e) := by
  cases e with
  | tree t x =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    rename_i starts
    split at ok <;> try contradiction
    rename_i body
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i refs
    split at ok <;> try contradiction
    rename_i kept
    exact holdsP b (closedP b free starts body first refs) starts body kept
  | loop l x =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    rename_i broken
    exact violationP b broken

/-- The exclusive limit counts states, buckets and memo entries on a
positive certificate, or stored states and the two offsets on a lasso.
It is not a byte limit or a bound on the cost of evaluating the model. -/
def evidenceSize : Evidence → Nat
  | .tree t (.past hs) => t.count + (hs.toList.map fun x => 1 + x.2.length).sum
  | .tree t (.due d) => t.count + d.left.toList.length
  | .loop l x => l.states.length + x.at_ + x.far

inductive Decision where
  | refused (why : Reason)
  | accepted (k : Occurrence) (asked : AskedT) (kind : Kind) (out : Outcome)

/-- The older and newer readings must concern the same single property. -/
def single (c : PastContext) : Option (AskedT × JudgedP) :=
  match c.older.standings, c.judged with
  | [(k, a)], [j] => if k = j.at_ then some (a, j) else none
  | _, _ => none

/-- The echoed position can veto a result. The actual occurrence, bound,
coverage and scope check all come from reading this graph. -/
def checkPast (g : Surface.Graph) (m : String) (limit : Nat) (echo : Occurrence)
    (e : Evidence) : Decision :=
  if evidenceSize e < limit then
    match prepare g m with
    | .error _ => .refused .source
    | .ok (plan, fs) =>
      match leftOut plan "fairness" with
      | .ok none =>
        match readP g m with
        | .error _ => .refused .source
        | .ok c =>
          if (fs.isEmpty && plan.pending.isEmpty && c.older.refined.steps.context.constraints.isEmpty &&
              c.older.refined.steps.properties.isEmpty) = true then
            if c.base.starts = [] then .refused .starts else
            match single c with
            | none => .refused .unsupported
            | some (a, j) =>
              if echo = j.at_ then
                match replay c j.at_ e with
                | some why => .refused why
                | none =>
                  if PastStatementV11.describes g m .Full [] none [] [(j.at_, a)] [j.brief]
                      c.base.scope (result j.at_ e) = true then
                    .accepted j.at_ a j.form.kind (result j.at_ e)
                  else .refused .description
              else .refused .occurrence
          else .refused .unsupported
      | _ => .refused .fairness
  else .refused .limit

theorem checkPast_sound {g m limit echo e k a kind out}
    (ok : checkPast g m limit echo e = .accepted k a kind out) :
    PastStatementV11.Claim g m .Full [] none [] [] [(k, a)] [(k, kind)] out ∧
    echo = k ∧ out = result k e ∧ evidenceSize e < limit ∧
    ∃ plan c, prepare g m = .ok (plan, []) ∧ leftOut plan "fairness" = .ok none ∧
      BoundP g m (coverageOf plan) c ∧ c.base.starts ≠ [] ∧ replay c k e = none := by
  unfold checkPast at ok
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i plan fs prep
  split at ok <;> try contradiction
  rename_i fair
  split at ok <;> try contradiction
  rename_i c rd
  split at ok <;> try contradiction
  rename_i plain
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i asked j pick
  split at ok <;> try contradiction
  rename_i echoed
  split at ok <;> try contradiction
  rename_i replayed
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
  obtain ⟨⟨⟨rfl, _⟩, filters⟩, steps⟩ := plain
  have b : BoundP g m c.base.scope c := ⟨rd, rfl⟩
  have h := PastStatementV11.claim desc (replay_sound b ⟨filters, steps⟩ replayed)
  rw [(PastStatementV11.recover_full h).2] at h
  refine ⟨h, echoed, rfl, size, plan, c, prep, fair, ⟨rd, ?_⟩, starts, replayed⟩
  unfold PastStatementV11.describes at desc
  split at desc <;> try contradiction
  rename_i prepared _ _ _
  cases prep.symm.trans prepared
  simp only [Bool.and_eq_true, decide_eq_true_eq] at desc
  exact desc.1.2.symm

/-- No change of certificate can turn a proved occurrence into a refuted one. -/
theorem checkPast_exclusive {g m n n' echo echo' e e' k a a' kind kind' l}
    (yes : checkPast g m n echo e = .accepted k a kind (.holds [] [k])) :
    checkPast g m n' echo' e' ≠ .accepted k a' kind' (.refuted k l) :=
  fun no => PastStatementV11.claim_exclusive (checkPast_sound yes).1 List.mem_cons_self
    (checkPast_sound no).1

end F0.V11.Compiled.PastMemo
