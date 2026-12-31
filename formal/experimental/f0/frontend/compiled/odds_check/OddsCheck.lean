import ProbStatementV11
import V11ProbCert

/-! Full-scope replay for one chance property. The ranks suggest answers.
Only the source supplies the program, scheduler alternatives, random outcomes
and goal. No probability distribution is part of the evidence. -/
namespace F0.V11.Compiled

open Surface (Graph)
open ProbStatementV11 (Outcome)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

structure OddsEvidence where
  cover : Tree
  ranks : Odds
  failingStart : Option V

def oddsOutcome (k : Occurrence) (e : OddsEvidence) : Outcome :=
  match e.failingStart with
  | none => .holds [k]
  | some v => .refuted k v

structure OddsLimits where
  states : Nat
  steps : Nat

inductive OddsError where
  | source | initFault | fairness | filters | steps | refinements | reduction | family | multiple | omitted
  | emptyStart | wrongSlot | wrongQuestion | stateLimit | stepLimit | depthLimit | rankLimit
  | initialCoverage | closure | invariant | deadlock | concreteFault | goalFault | gap
  | invalidOdds | notAllStarts | notStart | winningStart
  deriving DecidableEq, Repr

inductive OddsDecision where
  | refused (why : OddsError)
  | accepted (asked : List (Occurrence × AskedT)) (out : Outcome)

def loadErrorD : Refusal → OddsError
  | .stop .emptyStart => .emptyStart
  | .stop .initFault => .initFault
  | .gap _ => .gap
  | _ => .source

/-- Inspect the effective entries before empty settings can disappear. -/
def settingsD (g : Graph) (m : String) : Option OddsError :=
  match canonical g m with
  | .error _ => some .source
  | .ok (_, _, _, es) =>
    if es.any isFilter then some .filters
    else if es.any (sets ["step_properties"]) then some .steps
    else if es.any (sets ["view", "symmetry"]) then some .reduction
    else if es.any (sets ["fairness"]) then some .fairness
    else none

def askedD (g : Graph) (m : String) : List (Occurrence × AskedT) :=
  match answers g m with
  | .ok (_, xs) => xs.map (·.brief)
  | .error _ => []

def selectionD (c : ProbContext) : Option OddsError :=
  let r := c.older.older.older.refined
  if c.base.starts.isEmpty then some .emptyStart
  else if !r.standings.isEmpty then some .refinements
  else if r.steps.setting.isSome then some .steps
  else if c.judged.isEmpty then some .family
  else if c.judged.length != 1 then some .multiple
  else none

/-- Count the raw transitions, including duplicate outcomes. Bound depth
before doing lookups in an untrusted tree. The caller bounds framing and time. -/
def coverBudgetD (p : Program) : Nat → OddsLimits → Tree → Except OddsError OddsLimits
  | _, left, .leaf => .ok left
  | 0, _, .node .. => .error .depthLimit
  | depth + 1, left, .node l v r => do
    if left.states == 0 then throw .stateLimit
    let n := (legal.steps p v).length
    if n > left.steps then throw .stepLimit
    let rest ← coverBudgetD p depth ⟨left.states - 1, left.steps - n⟩ l
    coverBudgetD p depth rest r

def rankBudgetD : Nat → Nat → Map Nat → Except OddsError Nat
  | _, left, .leaf => .ok left
  | 0, _, .node .. => .error .depthLimit
  | depth + 1, left, .node l _ _ r => do
    if left == 0 then throw .rankLimit
    let rest ← rankBudgetD depth (left - 1) l
    rankBudgetD depth rest r

def limitsD (p : Program) (lim : OddsLimits) (e : OddsEvidence) : Except OddsError Unit := do
  let _ ← coverBudgetD p 128 lim e.cover
  let _ ← rankBudgetD 128 lim.states e.ranks.draws
  let _ ← rankBudgetD 128 lim.states e.ranks.leads
  return ()

def stateErrorD (p : Program) (v : V) : Option OddsError :=
  match p.diagnostic v with
  | .ok none => none
  | .ok (some (.predicateFalse _)) => some .invariant
  | .ok (some .deadlock) => some .deadlock
  | .gap _ => some .gap
  | _ => some .concreteFault

def goalErrorD (j : JudgedD) (v : V) : Option OddsError :=
  match j.truth v with
  | .ok _ => none
  | .fault => some .goalFault
  | .gap _ => some .gap

def treeErrorD (t : Tree) (bad : V → Option OddsError) (fallback : OddsError) :
    OddsError :=
  match t with
  | .leaf => fallback
  | .node l v r => (bad v).getD (treeErrorD l bad (treeErrorD r bad fallback))

def checkCoverD (c : ProbContext) (t : Tree) : Option OddsError :=
  let r := c.older.older.older.refined
  if c.base.starts.all t.has = true then
    if clean c.base t t = true then
      if opensAll r = true then
        if t.every (goodR r t) = true then none else some .refinements
      else some .refinements
    else some (treeErrorD t (stateErrorD c.base) .closure)
  else some .initialCoverage

/-- Diagnose only a rejected proof. An undefined goal anywhere on the
cover invalidates either proposed answer, even away from the start. -/
def rejectedD (c : ProbContext) (j : JudgedD) (e : OddsEvidence) : OddsError :=
  if !c.decided j e.cover e.ranks then treeErrorD e.cover (goalErrorD j) .invalidOdds
  else match e.failingStart with
    | none => .notAllStarts
    | some v => if mem v c.base.starts then .winningStart else .notStart

def replayOdds (c : ProbContext) (k : Occurrence) (e : OddsEvidence) : Bool :=
  match e.failingStart with
  | none => provesD c k e.cover e.ranks
  | some v => failsD c k e.cover e.ranks v

/-- The same safety proof and cover are required on both paths. The two
certificate theorems use Odds.sound on the choices of this bound program. -/
theorem replayOdds_sound {g m scope} {c : ProbContext} {k} {e : OddsEvidence}
    (bound : BoundD g m scope c)
    (free : c.older.older.older.refined.steps.context.constraints = [] ∧
      c.older.older.older.refined.steps.properties = [])
    (cover : checkCoverD c e.cover = none) (ok : replayOdds c k e = true) :
    ProbStatementV11.Verdict g m scope (oddsOutcome k e) := by
  simp only [checkCoverD] at cover
  split at cover <;> try contradiction
  rename_i starts
  split at cover <;> try contradiction
  rename_i body
  split at cover <;> try contradiction
  rename_i first
  split at cover <;> try contradiction
  rename_i edges
  have safe := closedP (all := e.cover) (boundP_of_boundW (boundW_of_boundD bound))
    free starts body first edges
  cases h : e.failingStart with
  | none =>
    simp only [oddsOutcome, replayOdds, h] at ok ⊢
    exact holdsD (all := e.cover) (x := e.ranks) bound ((safeD_nil bound).mpr safe) starts body ok
  | some v =>
    simp only [oddsOutcome, replayOdds, h] at ok ⊢
    exact violationD (all := e.cover) (x := e.ranks) bound safe starts body ok

/-- The occurrence and quantifier are redundant request labels. Check both
against the reader, then replay using only the reader's interpretation. -/
def checkOdds (g : Graph) (m : String) (k : Occurrence) (q : Question)
    (lim : OddsLimits) (e : OddsEvidence) : OddsDecision :=
  match settingsD g m with
  | some why => .refused why
  | none => match readD g m with
    | .error why => .refused (loadErrorD why)
    | .ok c =>
      if c.older.older.older.refined.steps.context.constraints.isEmpty = true then
        if c.older.older.older.refined.steps.properties.isEmpty = true then
          match selectionD c with
          | some why => .refused why
          | none => match c.at_ k with
            | none => .refused .wrongSlot
            | some j =>
              if j.ask = q then
                match limitsD c.base lim e with
                | .error why => .refused why
                | .ok _ => match checkCoverD c e.cover with
                  | some why => .refused why
                  | none =>
                    if replayOdds c k e = true then
                      if ProbStatementV11.describes g m .Full [] none [] (askedD g m) [] [] [k]
                          c.base.scope (oddsOutcome k e) = true then
                        .accepted (askedD g m) (oddsOutcome k e)
                      else .refused .omitted
                    else .refused (rejectedD c j e)
              else .refused .wrongQuestion
        else .refused .steps
      else .refused .filters

/-- A full source claim for precisely the requested occurrence and question.
No pending refinements and no unaccounted property occurrences. -/
theorem checkOdds_sound {g m k q lim e asked out}
    (ok : checkOdds g m k q lim e = .accepted asked out) :
    ProbStatementV11.Claim g m .Full [] none [] [] asked [] [] [k] out ∧
    out = oddsOutcome k e ∧ asked = askedD g m ∧ settingsD g m = none ∧
    ∃ (c : ProbContext) (j : JudgedD), BoundD g m c.base.scope c ∧
      c.at_ k = some j ∧ j.ask = q ∧ selectionD c = none ∧
      limitsD c.base lim e = .ok () ∧ checkCoverD c e.cover = none ∧ replayOdds c k e = true := by
  unfold checkOdds at ok
  split at ok <;> try contradiction
  rename_i settings
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  rename_i filters
  split at ok <;> try contradiction
  rename_i steps
  split at ok <;> try contradiction
  rename_i selected
  split at ok <;> try contradiction
  rename_i j slot
  split at ok <;> try contradiction
  rename_i question
  split at ok <;> try contradiction
  rename_i limits
  split at ok <;> try contradiction
  rename_i cover
  split at ok <;> try contradiction
  rename_i replayed
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  have b : BoundD g m c.base.scope c := ⟨read, rfl⟩
  have h := ProbStatementV11.claim desc (replayOdds_sound b
    ⟨List.isEmpty_iff.mp filters, List.isEmpty_iff.mp steps⟩ cover replayed)
  rw [(ProbStatementV11.recover_full h).2] at h
  exact ⟨h, rfl, rfl, settings, c, j, b, slot, question, selected, limits, cover, replayed⟩

end F0.V11.Compiled
