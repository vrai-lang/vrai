import InstanceCollectionCase
import InstanceCollectionDamage

namespace F0029.Instance.Case
open _root_.Surface
open Pipeline.Surface.Tr (Cx trDest)
open Collection (damage eval shape)
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem constantAgreement :
    witness.produced ∧
    Check.checkModelInfo subject.1 subject.2 true false = Calls.atBodies finalState ∧
    Check.defineConsts.run declared = .ok ([],finalState) ∧
    requests ≠ [] ∧ requests.map Schedule.Input.key = witness.constantKeys ∧
    Schedule.listed constants annotations requests ∧
    ∀ i ∈ requests, Collection.Agrees witness finalState 16 i :=
  ⟨witness.origin.1,afterConstants,constantPass,values.1,
    requestsMatch.2.1.symm.trans bindings.keys,requestsMatch.2.2,values.2⟩

theorem rejectDamage : translated.rows ≠ [] ∧ ∀ r ∈ translated.rows,
    TypedTLA.HasTypeM .empty (fun _ => none) (damage r.expr) (shape r.input.type) ∧
    Collection.success (eval (damage r.expr)) = true ∧
    witness.sourceValues.lookup r.input.key ≠ some (eval (damage r.expr)) ∧
    witness.coreValues.lookup r.input.key ≠ some (eval (damage r.expr)) := by
  have intact := translated.exact
  refine ⟨fun h => values.1 (intact.symm.trans (by rw [h]; rfl)),?_⟩
  intro r hr
  have member : r.input ∈ requests := intact ▸ List.mem_map_of_mem hr
  obtain ⟨_,v,src,core,t⟩ := values.2 _ member
  obtain ⟨typed,ok,ne⟩ := translated.reject (by kernel_rfl) r hr
  let cx : Cx := {st := finalState,unit := 0,fn := "",consts := [r.input.key]}
  have wrong : TypedTLA.EvalRes.ok v ≠ eval (damage r.expr) := by
    intro eq
    apply ne (cx := cx) rfl rfl 0
    rw [t (cx := cx) rfl rfl,eq]
  rw [src,core]
  exact ⟨typed,ok,fun h => wrong (Option.some.inj h),fun h => wrong (Option.some.inj h)⟩

#print axioms constantAgreement
#print axioms rejectDamage
run_cmd Induction.audit ``constantAgreement
run_cmd Induction.audit ``rejectDamage
end F0029.Instance.Case
