import CheckConstrained

/-! Experimental v2 checker. No search or caller-supplied method names enter this module. -/
namespace F0.V11.Compiled

open Surface (Graph)
open SourceDraft (Setting)
open SourceStatementV11 (slots)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Full coverage under the ordered, nonempty source filters only. -/
structure FilteredReply where private mk ::
  schemaVersion : Nat
  requestId : String
  model : String
  labels : FilterLabels
  positions : List Setting
  duties : List Duty
  verdict : Verdict

private def cutReason : CutError → Reason
  | .plain => .unsupported "empty filters"
  | .projection | .description => .unsupported "incomplete scope"
  | .noAdmittedStart => .unsupported "no admitted start"
  | .excludedFailure => .unsupported "excluded failure"
  | .filterFault => .unsupported "filter fault"
  | .program => .invalid "F0.V11.Compiled.CutError.program"
  | .filterCount => .invalid "F0.V11.Compiled.CutError.filterCount"
  | .filters => .invalid "F0.V11.Compiled.CutError.filters"
  | .initialCoverage => .invalid "F0.V11.Compiled.CutError.initialCoverage"
  | .missingSuccessor => .invalid "F0.V11.Compiled.CutError.missingSuccessor"
  | .unclean => .invalid "F0.V11.Compiled.CutError.unclean"
  | .trailStart => .invalid "F0.V11.Compiled.CutError.trailStart"
  | .filteredTrail => .invalid "F0.V11.Compiled.CutError.filteredTrail"
  | .invalidTrail => .invalid "F0.V11.Compiled.CutError.invalidTrail"

/-- Keep the exact evidence that was replayed. In particular a safe answer
reports the number of nodes of that tree, not the search's visited count. -/
def Evidence.verdictFor (p : Program) : Evidence → Verdict
  | .tree t => .safe t.count
  | .trail tr f => .violation (failedDuty p f) f tr.reverse

private def namedDuty (p : Program) : Evidence → Bool
  | .tree _ => true
  | .trail _ f => decide (failedDuty p f ∈ dutiesOf p)

def checkFilteredBytes (r : RequestBytes) (g : Graph) (bytes : ByteArray) :
    Except Reason FilteredReply :=
  if r.schemaVersion ≠ 2 then .error (.unsupported "version")
  else if matchesGraph r g = false then .error (.invalid "graph identity")
  else if bytes.size > min r.limits.budget 67108864 then .error (.exhausted "proposal bytes")
  else match Wire.checkLimits r.limits bytes with
    | .error why => .error why
    | .ok _ => match decodeEvidence bytes with
      | none => .error (.invalid "proposal encoding")
      | some e => match readC g r.model with
        | .error _ => .error (.unsupported "program")
        | .ok c =>
          if namedDuty c.base e then
            match checkConstrained g r.model (labelsOf (sourceFilters c)) e with
            | .refused why => .error (cutReason why)
            | .underFilters ks _ =>
              .ok ⟨r.schemaVersion, r.requestId, r.model, labelsOf (sourceFilters c),
                ks, dutiesOf c.base, e.verdictFor c.base⟩
          else .error (.invalid "failure slot")

private theorem replayOutcome {c e out} (h : replayUnder c e = .ok out) :
    (Evidence.verdictFor c.base e).outcome = out := by
  cases e with
  | tree t =>
    simp only [replayUnder] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    rfl
  | trail tr f =>
    simp only [replayUnder] at h
    split at h
    · cases h
      simp [Evidence.verdictFor, Verdict.outcome]
    · split at h <;> try contradiction
      split at h <;> contradiction

structure FilteredResult (r : RequestBytes) (g : Graph) (bytes : ByteArray)
    (o : FilteredReply) (c : Context) (e : Evidence) : Prop where
  version : r.schemaVersion = 2 ∧ o.schemaVersion = r.schemaVersion
  binding : matchesGraph r g = true ∧ o.requestId = r.requestId ∧ o.model = r.model
  budget : bytes.size ≤ min r.limits.budget 67108864
  limits : Wire.checkLimits r.limits bytes = .ok ()
  decoded : decodeEvidence bytes = some e
  bound : BoundC g r.model .full c
  names : o.labels = labelsOf (sourceFilters c)
  nonempty : o.positions ≠ []
  projection : o.labels.map Prod.fst = o.positions
  source : ∃ plan fs, prepare g r.model = .ok (plan, fs) ∧
    plan.pending = [] ∧ SourceDraft.omitted plan = [] ∧
    o.labels = labelsOf fs ∧ o.positions = slots fs
  duties : o.duties = dutiesOf c.base
  exactVerdict : o.verdict = e.verdictFor c.base
  failed : ∀ tr f, e = .trail tr f → failedDuty c.base f ∈ o.duties
  replayed : replayUnder c e = .ok o.verdict.outcome
  checked : checkConstrained g r.model o.labels e = .underFilters o.positions o.verdict.outcome
  claim : SourceStatementV11.Claim g r.model .Full o.positions [] o.verdict.outcome

theorem filteredResult_of_ok {r g bytes o} (ok : checkFilteredBytes r g bytes = .ok o) :
    ∃ c e, FilteredResult r g bytes o c e := by
  unfold checkFilteredBytes at ok
  split at ok <;> try contradiction
  rename_i ver
  split at ok <;> try contradiction
  rename_i graph
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i limits
  split at ok <;> try contradiction
  rename_i e decoded
  split at ok <;> try contradiction
  rename_i c rd
  split at ok <;> try contradiction
  rename_i duty
  split at ok <;> try contradiction
  rename_i ks out checked
  cases ok
  obtain ⟨ne, claim, plan, fs, other, prep, bound, pending, omitted, slotsEq, _, labels, run⟩ :=
    checkConstrained_sound checked
  have same : other = c := Except.ok.inj (bound.1.symm.trans rd)
  subst other
  have outcome := replayOutcome run
  rw [← outcome] at checked claim run
  refine ⟨c, e, ⟨⟨Decidable.of_not_not ver, rfl⟩, ⟨?_, rfl, rfl⟩, Nat.le_of_not_gt size,
    limits, decoded, bound, rfl, ne, ?_, ⟨plan, fs, prep, pending, omitted, labels, slotsEq⟩,
    rfl, rfl, ?_, run, checked, claim⟩⟩
  · simpa using graph
  · change (labelsOf (sourceFilters c)).map Prod.fst = ks
    rw [labels, slotsEq]
    simp [labelsOf, slots, Function.comp_def]
  · intro tr f eq
    subst e
    exact of_decide_eq_true duty

/-- Faithful export fixes the graph for every submission of this request.
No other allowed bytes can establish the opposite outcome. -/
theorem checkFilteredBytes_sound (spec : Translation) (r : RequestBytes) (g : Graph)
    (bytes : ByteArray) (o : FilteredReply) (faithful : FaithfulExport spec r g)
    (ok : checkFilteredBytes r g bytes = .ok o) :
    (∃ c e, FilteredResult r g bytes o c e) ∧
    (∀ h q other, FaithfulExport spec r h → checkFilteredBytes r h q = .ok other →
      ∀ tr f, ¬ ((o.verdict.outcome = .safe ∧ other.verdict.outcome = .violation tr f) ∨
        (other.verdict.outcome = .safe ∧ o.verdict.outcome = .violation tr f))) := by
  refine ⟨filteredResult_of_ok ok, ?_⟩
  intro h q other fh accepted tr f
  have same : g = h := Option.some.inj (faithful.2.1.symm.trans fh.2.1)
  subst h
  obtain ⟨_, _, left⟩ := filteredResult_of_ok ok
  obtain ⟨_, _, right⟩ := filteredResult_of_ok accepted
  have a := left.checked
  have b := right.checked
  rintro (⟨x, y⟩ | ⟨x, y⟩)
  · rw [x] at a
    rw [y] at b
    exact checkConstrained_exclusive a b
  · rw [x] at b
    rw [y] at a
    exact checkConstrained_exclusive b a

end F0.V11.Compiled
