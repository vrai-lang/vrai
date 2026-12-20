import InstanceScheduleReads
import InstanceLiveCase

/- Translate each direct integer literal using the state after the
entire two-pass schedule, including all preceding map literals. -/
namespace F0029.Instance.Case
open _root_.Surface Pipeline.Surface.Tr
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def inContext (k : String) : Cx :=
  {st := finalState, unit := 0, fn := "", consts := [k]}

def evaluation (v : Literal.Entry) (fuel : Nat) :=
  (trDest (fuel+3) .empty (fun _ => none) (inContext v.key) .int .int (.mk (.int v.n) v.pos)).map
    (fun t => TypedTLA.evalM machineCfg .empty (fun _ => none) t.e)

theorem scheduled : literals ≠ [] ∧ ∀ v ∈ literals, ∀ fuel,
    evaluation v fuel = .ok (Raw.literal v.n) ∧
    witness.sourceValues.lookup v.key = some (Raw.literal v.n) ∧
    witness.coreValues.lookup v.key = some (Raw.literal v.n) := by
  have all : literals.map (fun v => (Schedule.types proof.after).lookup (Family.Decl.slot v.pos)) =
      literals.map (fun _ => some Check.Ty.int) := by kernel_rfl
  refine ⟨live.1,?_⟩
  intro v hv fuel
  obtain ⟨hit,_,plain⟩ := reads (cx := inContext v.key) rfl v.pos
  have recorded := hit.trans (List.map_inj_left.mp all v hv)
  refine ⟨?_,(live.2 v hv).source,(live.2 v hv).core⟩
  unfold evaluation
  rw [Literal.translate (cx := inContext v.key) recorded plain]
  exact congrArg Except.ok (Raw.literal_correct v.n)

#print axioms scheduled
run_cmd Induction.audit ``scheduled
end F0029.Instance.Case
