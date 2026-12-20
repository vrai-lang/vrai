import ReadBackComposed

/- Prove the reference invariant directly over arbitrary histories.
   The admission experiment cannot run a second state-space search. -/
namespace SourceSem.EffectLink
open Composed

theorem mem_reads_back (b : TypedTLA.Behavior (W (List Int)))
    (hb : (model.toSpec (Handler.keyed mem) memInit).IsBehavior b) : ReadsBack b := by
  refine Spec.reachable_inv _ (Inv := fun w => w.1.got = w.1.want) ?_ ?_ hb
  · intro w hw
    rw [show w.1 = ⟨0,0,0⟩ from hw.1]
  · intro a ha w _ o hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp only [EModel.bound, model, Prog.inWorld, Prog.lift, Prog.handle, Handler.at,
      Act.run_bind, Act.run_zoom, Act.run_get, Act.run_assume, Handler.run_keyed,
      mem, Act.modify, Act.run_det, Act.run_set, Out.mapState, Lens.fst, Lens.snd,
      Lens.key] at hr
    simp [and_assoc] at hr
    rw [hr.2]
    rfl

end SourceSem.EffectLink
