import WithinRank
import V11ConfinedCert
import FairRank

namespace F0.V11.WithinRank
open FairRank

def accepts (c : FairContext) (p : Evidence) (all : Tree) (v : V) : Bool :=
  let ctx := c.base.steps.context
  goodC ctx all v && c.base.steps.heldAt v && goodR c.whole all v &&
  c.model.fairness.answered v && p.checksAt (onward ctx) c v

theorem sound {g m c all p} (bound : read g m = some c)
    (count : p.ranks.length = c.judged.length)
    (starts : startsC c.base.steps.context all = true) (first : opensAll c.whole = true)
    (closed : closesQ (confined c) all p.ways = true)
    (each : EachState (accepts c p all) all) :
    Claim g m (c.all.map (·.at_)) := by
  have h : ∀ v, all.Mem v → accepts c p all v = true := fun _ h => Tree.every_mem each h
  simp only [accepts, Bool.and_eq_true] at h
  have body : CleanC c.base.steps.context all all := every_of_mem fun v m => (h v m).1.1.1.1
  have steps : Held c.base.steps all := every_of_mem fun v m => (h v m).1.1.1.2
  have maps : Refines c.whole all all := every_of_mem fun v m => (h v m).1.1.2
  have cover := insideC starts body
  have hit := fun v r => h v (cover v r)
  refine ⟨c, bound, rfl, ⟨⟨closedC starts body, StepContext.holds_tree cover steps⟩,
    holds_tree cover first maps⟩, fun v r => ⟨Fairness.answered_iff.mp (hit v r).1.2,
    closesQ_sound closed v (cover v r)⟩, fun f hf => ?_⟩
  obtain ⟨rank, check⟩ := Evidence.checked (I := c.base.steps.context.Within)
    (next := onward c.base.steps.context) count (fun v r => (hit v r).2) hf
  refine ⟨fun v r => ?_, fun _ b fair _ follows => ?_⟩
  · have := check v r
    simp only [checksBy, Bool.and_eq_true] at this
    exact ⟨_, Refined.seen_of this.1.1.2, Fairness.answered_iff.mp this.1.2⟩
  · refine keepsAlong (fun n => check _ (b.within n)) (fun n => ?_) fair follows
    exact List.mem_cons.mpr (Context.runs_onward b.runs n)

end F0.V11.WithinRank
