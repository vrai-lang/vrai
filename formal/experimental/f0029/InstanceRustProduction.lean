import InstanceRustParts

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Instance.Run (header idx methods)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

/-- Frame observations used by the stateful, invariant-only translation. -/
def Minimal (s : St) (rs : List Frame.Ref) (d : Bool) : Prop :=
  Tr.stateless s = false ∧ Tr.deadlockOf s = .ok d ∧
  Family.requests s = rs.map Frame.Ref.expr ∧
  Tr.setting s "assumptions" = none ∧ Tr.setting s "fairness" = none ∧
  Tr.setting s "constraints" = none ∧ Tr.setting s "step_constraints" = none ∧
  Tr.setting s "step_properties" = none ∧ Tr.setting s "terminal" = none ∧
  Tr.setting s "properties" = none

theorem minimal : Minimal recordedState header.invs header.deadlock := by
  have h : Family.Reads recordedState Instance.Run.frame := readFinal log
  refine ⟨h.stateful,h.policy.trans (by kernel_rfl),h.ordered.trans (by kernel_rfl),?_⟩
  simp only [Tr.setting,Tr.entriesOf,h.expanded,Except.toOption,Option.map,Option.getD]
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl⟩

def ordinaryModel (M : Pipeline.Model) (d : Bool) : Pipeline.Model :=
  { init := M.init, next := M.next, invs := M.invs, deadlock := d, cfg := elabCfg }

theorem candidate : ordinaryModel capture.2.1 header.deadlock = capture.2.1 := by
  kernel_rfl

/-- Any typed action pair and predicate list satisfying Parts suffice
    when the frame has no additional obligations or generated prefix. -/
theorem assemble {s : St} {S : TypedTLA.Ty} {b : Tr.Behavior} {c : Check.Ty}
    {M : Pipeline.Model} {rs : List Frame.Ref} {d : Bool}
    (frm : Minimal s rs d) (state : Tr.stateOf s = .ok (c,S))
    (actions : Tr.behaviorOf s = .ok b)
    (gen : Tr.typeOkOf s c S b.init.2.1 = .ok none)
    (typed : Parts s S b rs M) :
    ∃ t, Tr.trModel s = .ok t ∧ t.S = S ∧ t.M = ordinaryModel M d := by
  obtain ⟨live,dead,refs,a,f,x,y,z,u,_⟩ := frm
  obtain ⟨⟨i,init,ie⟩,⟨n,step,ne⟩,⟨ps,pred,pe⟩⟩ := typed
  unfold Family.requests at refs
  simp only [Tr.trModel,Tr.trModelWith,Tr.fairOf,f,live,Bool.false_eq_true,↓reduceIte,state,actions,Bind.bind,
    Except.bind,a,x,y,z,u,refs,Option.map_none,Option.getD_none,List.mapM_nil,
    Option.mapM_none,pure,Except.pure,init,step,gen,pred,dead]
  refine ⟨_,rfl,rfl,?_⟩
  simp only [ordinaryModel,Option.toList_none,List.nil_append,List.map_nil,
    ie,ne,pe]

theorem productionModel :
    ∃ t, Tr.trModel recordedState = .ok t ∧ t.S = layout ∧ t.M = capture.2.1 := by
  have gen : Tr.typeOkOf recordedState (.def_ idx) layout behavior.init.2.1 =
      .ok none := noGenerated log
  obtain ⟨t,ok,eq,m⟩ := assemble minimal reads.state reads.behavior gen parts
  exact ⟨t,ok,eq,m.trans candidate⟩

#print axioms productionModel
run_cmd Induction.audit ``productionModel

/-- Preserve the order and multiplicity of the written references. -/
theorem resolvedNames (v : Log) {rs : List Frame.Ref} {ds : List Tr.ResolvedFn}
    (subset : rs ⊆ header.invs) (present : rs.mapM resolvePredicate = some ds) :
    (rs.map Frame.Ref.expr).mapM (Tr.refName (finalLog v)) =
      .ok (ds.map fun d => d.1.name.text) := by
  induction rs generalizing ds with
  | nil =>
    simp at present
    subst ds
    rfl
  | cons p ps ih =>
    have mem : p ∈ refs header := .tail _ (.tail _ (subset (.head _)))
    obtain ⟨m,src,read,_⟩ := resolution v mem
    rw [List.mapM_cons,resolvePredicate,src] at present
    cases rest : ps.mapM resolvePredicate with
    | none => rw [rest] at present; contradiction
    | some tail =>
      rw [rest] at present
      cases Option.some.inj present
      rw [List.map_cons,List.mapM_cons,ih (fun _ hm => subset (.tail _ hm)) rest]
      simp only [Tr.refName,read,Bind.bind,Except.bind,pure,Except.pure,List.map_cons]

theorem ignored : Tr.ignoredOf recordedState true [] = [] := by
  have h : Family.Reads recordedState Instance.Run.frame := readFinal log
  unfold Tr.ignoredOf Tr.entriesOf
  simp only [h.expanded,Except.toOption,Option.map,Option.getD]
  decide +kernel

structure Describes (t : Tr.TFull) (S : TypedTLA.Ty) (M : Pipeline.Model)
    (b : Tr.Behavior) (names : List String) : Prop where
  layout : t.model.S = S
  same : t.model.M = M
  state : t.state = b.state
  namesOk : t.invNames = names
  active : t.assumptionsOnly = false
  ignored : t.ignored = []
  errors : t.propErrs = []
  props : t.props = []

theorem completeModel {s : St} {S : TypedTLA.Ty} {b : Tr.Behavior} {c : Check.Ty}
    {M : Pipeline.Model} {rs : List Frame.Ref} {d : Bool} {names : List String}
    (frm : Minimal s rs d) (state : Tr.stateOf s = .ok (c,S))
    (actions : Tr.behaviorOf s = .ok b)
    (gen : Tr.typeOkOf s c S b.init.2.1 = .ok none)
    (model : ∃ t, Tr.trModel s = .ok t ∧ t.S = S ∧ t.M = M)
    (read : (rs.map Frame.Ref.expr).mapM (Tr.refName s) = .ok names)
    (noneIgnored : Tr.ignoredOf s true [] = []) :
    ∃ t, Tr.trFull s = .ok t ∧ Describes t S M b names := by
  obtain ⟨live,_,refs,_,f,x,y,z,u,p⟩ := frm
  obtain ⟨m,ok,rfl,rfl⟩ := model
  unfold Family.requests at refs
  simp only [Tr.trFull,Tr.trFullFrom,ok,live,Bool.false_eq_true,↓reduceIte,state,actions,Bind.bind,
    Except.bind,x,y,z,u,refs,Option.map_none,Option.getD_none,List.mapM_nil,
    Option.mapM_none,pure,Except.pure,gen,read]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  all_goals simp only [Tr.propsOf,p,Option.map_none,Option.getD_none,List.foldl_nil,
    noneIgnored]

theorem translation :
    ∃ t, Tr.trFull recordedState = .ok t ∧
      Describes t layout capture.2.1 behavior (predicateFns.map fun d => d.1.name.text) :=
  completeModel minimal reads.state reads.behavior (noGenerated log) productionModel
    (resolvedNames log (fun _ hm => hm) compactPredicates) ignored

#print axioms translation
run_cmd Induction.audit ``translation

/-- A different policy can leave both actions and all predicates
    unchanged. Such a candidate still cannot be the translated model. -/
theorem rejectPolicy {t : Tr.TFull} (ok : Tr.trFull recordedState = .ok t) :
    t.model.M ≠ {capture.2.1 with deadlock := !capture.2.1.deadlock} := by
  obtain ⟨u,actual,desc⟩ := translation
  have eq := Except.ok.inj (ok.symm.trans actual)
  subst t
  rw [desc.same]
  intro wrong
  have flipped := congrArg Pipeline.Model.deadlock wrong
  simp at flipped

#print axioms rejectPolicy
run_cmd Induction.audit ``rejectPolicy

end F0029.RustSearch.Kernel
