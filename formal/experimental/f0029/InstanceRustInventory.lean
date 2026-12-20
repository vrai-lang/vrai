import InstanceRustProduction

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Instance.Run (header idx methods)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def claimsAt := inventoryAt header.invs capture.2.1.invs 0

theorem claims {t : Tr.TFull} (ty : t.model.S = layout) :
    CertifiedRun.claims recordedState t = .ok claimsAt ∧
    capture.2.1.invs.length = header.invs.length := by
  obtain ⟨ps,pred,eq⟩ := parts.2.2
  have written : CertifiedRun.refs recordedState "invariants" =
      header.invs.map Frame.Ref.expr := minimal.2.2.1
  unfold claimsAt
  rw [← eq,List.length_map]
  refine claimsOf ty (noOffset log reads) written pred ?_
  intro p mem
  obtain ⟨m,_,_,resolved⟩ := resolution log (p := p) (.tail _ (.tail _ mem))
  exact ⟨m.2,resolved⟩

#print axioms claims
run_cmd Induction.audit ``claims

-- Project the preserved entries through effect clearing. Reducing the
-- entire final state just to obtain this equality dominates checking.
theorem entries : recordedState.model.entries = header.entries := by
  have project {s t : St} {v : Log} {hs h} (done : Resolved hs h (putLog s v) t) :
      (clearEffects t).model.entries = s.model.entries := congrArg ResolvedModel.entries done.model
  have same : recordedState.model.entries = Instance.Run.declared.model.entries :=
    project (resolves log)
  exact same.trans ((congrArg ResolvedModel.entries Instance.Run.tables.model).trans
    (by kernel_rfl))

theorem resolveAt (i) : recordedState.resAt.get? i = Instance.Run.annotations.res i :=
  congrArg (fun a : Notes => a.res i) reads.book

theorem alignment {t : Tr.TFull}
    (desc : Describes t layout capture.2.1 behavior (predicateFns.map fun d => d.1.name.text)) :
    AlignmentCases (fun rs sites b =>
      align {capture.1 with requests := rs, sites} recordedState t b produced) := by
  have actions : Tr.behaviorOf recordedState = .ok behavior := reads.behavior
  have gen : CertifiedRun.generated recordedState = .ok [] := noOffset log reads
  simp -zeta only [align,desc.same,desc.active,desc.ignored,desc.errors,desc.props,
    cleared,entries,actions,minimal.2.1,(claims desc.layout).1,gen,
    alignOne,CertifiedRun.resolve,resolveAt,readBodies,definitionAt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> kernel_rfl

#print axioms alignment
run_cmd Induction.audit ``alignment

/-- Determinism identifies both witnesses used by Components.establish
    with the two inputs checked by alignment. -/
theorem inventory {t : Tr.TFull}
    (desc : Describes t layout capture.2.1 behavior (predicateFns.map fun d => d.1.name.text))
    (b c) (bound : _root_.Scope.Bound limits capture.1.graph capture.1.call b)
    (ok : Machine.produce capture.1.graph capture.1.id.model = some c) :
    align capture.1 recordedState t b c = .ok () := by
  exact inventoryOf (alignment desc).1 b c bound ok

theorem established : Established capture.1 capture.2.2 := by
  obtain ⟨t,full,desc⟩ := translation
  exact finish plainResidual passedState full (noEffects log _ _) desc.same (inventory desc)

#print axioms established
run_cmd Induction.audit ``established

end F0029.RustSearch.Kernel
