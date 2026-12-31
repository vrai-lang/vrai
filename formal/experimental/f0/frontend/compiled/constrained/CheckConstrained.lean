import CheckBytes
import V11ConstrainCert

/-! Experimental finite safety under the source filters. The caller supplies
redundant filter labels and evidence, never the program or the predicates.
There is deliberately no projection into the plain v1 reply. -/
namespace F0.V11.Compiled

open Surface (Graph)
open SourceDraft (Setting)
open SourceStatementV11 (Outcome slots)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

-- Several methods may share a slot. Preserve their names and multiplicities.
abbrev FilterLabels := List (Setting × String)

def labelsOf (fs : List Filter) : FilterLabels :=
  fs.map fun f => (f.setting, f.name)

def sourceFilters (c : Context) : List Filter := c.constraints.map (·.source)

inductive CutError where
  | program | plain | projection | description | filterCount | filters | noAdmittedStart
  | initialCoverage | missingSuccessor | excludedFailure | filterFault | unclean
  | trailStart | filteredTrail | invalidTrail
  deriving DecidableEq, Repr

inductive ConstrainedDecision where
  | refused (why : CutError)
  /-- All duties under these filters. Violation witnesses are last state first. -/
  | underFilters (ks : List Setting) (out : Outcome)

-- Diagnose only rejected covers. Nothing on this path can grant acceptance.
def coverError (c : Context) (all : Tree) : Tree → Option CutError
  | .leaf => none
  | .node l v r =>
    (coverError c all l).orElse fun _ =>
      if !admitted c none v then some .unclean else
      match c.base.look v with
      | .ok (ws, none) =>
        let issue := ws.findSome? fun w =>
          if lands c all (some v) w then none else
          match c.lets (some v) w with
          | .ok true => some CutError.missingSuccessor
          | .ok false => some CutError.excludedFailure
          | _ => some CutError.filterFault
        issue.orElse fun _ => coverError c all r
      | _ => some .unclean

def replayUnder (c : Context) : Evidence → Except CutError Outcome
  | .tree t =>
    if startsC c t = true then
      if t.every (goodC c t) = true then .ok .safe
      else .error ((coverError c t t).getD .unclean)
    else .error .initialCoverage
  | .trail tr f =>
    if brokenC c tr f = true then .ok (.violation tr f)
    else if !beginsAtStart c.base tr then .error .trailStart
    else if broken c.base tr f then .error .filteredTrail
    else .error .invalidTrail

theorem replayUnder_sound {g m c e out} (bound : BoundC g m .full c)
    (ok : replayUnder c e = .ok out) : SourceStatementV11.Verdict g m .full out := by
  cases e with
  | tree t =>
    simp only [replayUnder] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i body
    cases ok
    exact safeC bound first body
  | trail tr f =>
    simp only [replayUnder] at ok
    split at ok
    · rename_i bad
      cases ok
      exact violationC bound bad
    · split at ok <;> try contradiction
      split at ok <;> contradiction

/-- Only full coverage under the nonempty ordered source filters. The labels
must also agree within a single list-valued setting. -/
def checkConstrained (g : Graph) (m : String) (labels : FilterLabels)
    (e : Evidence) : ConstrainedDecision :=
  match readC g m with
  | .error _ => .refused .program
  | .ok c =>
    if slots (sourceFilters c) = [] then .refused .plain
    else if c.base.scope = .full then
      if SourceStatementV11.describes g m .Full (slots (sourceFilters c)) .full = true then
        if labels = labelsOf (sourceFilters c) then
          if c.base.starts.all (fun v => c.lets none v == .ok false) then
            .refused .noAdmittedStart
          else match replayUnder c e with
            | .error why => .refused why
            | .ok out => .underFilters (slots (sourceFilters c)) out
        else .refused (if labels.length = c.constraints.length then .filters else .filterCount)
      else .refused .description
    else .refused .projection

/-- Acceptance means all duties under these filters. The slots belong both
to the original plan and to the very context that checked the evidence. -/
theorem checkConstrained_sound {g m labels e ks out}
    (ok : checkConstrained g m labels e = .underFilters ks out) :
    ks ≠ [] ∧ SourceStatementV11.Claim g m .Full ks [] out ∧
    ∃ plan fs c, prepare g m = .ok (plan, fs) ∧ BoundC g m .full c ∧
      plan.pending = [] ∧ SourceDraft.omitted plan = [] ∧
      ks = slots fs ∧ ks = c.constraints.map (·.source.setting) ∧
      labels = labelsOf fs ∧ replayUnder c e = .ok out := by
  unfold checkConstrained at ok
  split at ok <;> try contradiction
  rename_i c rd
  split at ok <;> try contradiction
  rename_i nonempty
  split at ok <;> try contradiction
  rename_i scope
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i named
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i result replayed
  cases ok
  have bound : BoundC g m .full c := ⟨rd, scope⟩
  have h := SourceStatementV11.claim desc (replayUnder_sound bound replayed)
  have pending := (SourceStatementV11.recover_full h rfl).1
  rw [pending] at h
  refine ⟨nonempty, h, ?_⟩
  obtain ⟨other, readOther, same⟩ := SourceStatementV11.claim_slots h
  rw [show other = c from Except.ok.inj (readOther.symm.trans rd)] at same
  obtain ⟨plan, fs, d, _⟩ := h
  have fromPlan : sourceFilters c = fs := (attached d.prepared rd).1
  exact ⟨plan, fs, c, d.prepared, bound, d.requests.symm, d.omissions.symm,
    d.slots, same, named.trans (congrArg labelsOf fromPlan), replayed⟩

/-- Even independently supplied labels, trees and trails cannot give
opposite results for the same graph and model. -/
theorem checkConstrained_exclusive {g m a b e e' ks ks' tr f}
    (safeResult : checkConstrained g m a e = .underFilters ks .safe)
    (failure : checkConstrained g m b e' = .underFilters ks' (.violation tr f)) : False :=
  SourceStatementV11.claim_exclusive (checkConstrained_sound safeResult).2.1
    (checkConstrained_sound failure).2.1

end F0.V11.Compiled
