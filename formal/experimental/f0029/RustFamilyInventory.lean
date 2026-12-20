import RustFamilyPacket

namespace F0029.RustSearch.Kernel.Anchor
open Pipeline.Surface Induction.Run Family.Decl
open _root_.Surface.Check (St ResolvedModel)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem alignment {s : St} (c : Induction.Run.Components size s) :
    AlignmentCases (fun rs sites b =>
      align {Kernel.capture.1 with requests := rs, sites} s translated b produced) := by
  obtain ⟨u,v,a,run⟩ := checkerAcceptance size positive
  have same : s = clearEffects v :=
    congrArg Prod.snd (Except.ok.inj (c.check.symm.trans run))
  have es : s.model.entries = (specialized (labels size)).entries := by
    rw [same]
    exact (congrArg ResolvedModel.entries a.model).trans (by kernel_rfl)
  have defAt (x : String) : s.fnDefs.get? x = (byKey methods x).map (fun h => (h.2,0)) := by
    have defs : s.fnDefs = (declared (labels size)).fnDefs := by rw [same]; exact a.defs
    rw [defs]
    exact (lookupKey (tablesAt _) x).1
  have resAt (x) : s.resAt.get? x = (annotations (labels size)).res x := by
    obtain ⟨last,ok,book⟩ := annotated size positive
    have eq : s = resultAt (labels size) last :=
      congrArg Prod.snd (Except.ok.inj (c.check.symm.trans ok.1))
    rw [eq]
    exact congrArg (fun n : Notes => n.res x) book
  have gen : CertifiedRun.generated s = .ok [] := by
    have none : Tr.typeOkOf s (.def_ stateId) stateShape route.init.2.1 = .ok none := c.ranges
    simp only [CertifiedRun.generated,c.state,c.behavior,Bind.bind,Except.bind,none]
    rfl
  have cfg := Induction.Run.settings c positive
  have resolved : ∀ p ∈ header.invs, ∃ f, CertifiedRun.resolve s p.expr = .ok (f,0,key p) := by
    intro p mem
    obtain ⟨link,m,_,fn⟩ := a.resolution.reference p (.tail _ (.tail _ mem))
    rw [same]
    exact ⟨m.2,(resolvedAfterClear link fn).2⟩
  have written : CertifiedRun.refs s "invariants" = header.invs.map Frame.Ref.expr := cfg.invs
  have items := (claimsOf (t := translated) rfl gen written c.goals.terms resolved).1
  simp -zeta only [align,c.effects,es,c.behavior,cfg.deadlock,items,gen,alignOne,
    CertifiedRun.resolve,resAt,defAt]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> kernel_rfl

#print axioms alignment
run_cmd Induction.audit ``alignment
end F0029.RustSearch.Kernel.Anchor
