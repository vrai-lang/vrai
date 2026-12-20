import InstanceRustProduction

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Instance.Run (header idx methods)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def claimAt (p : Frame.Ref) (i : Nat) (e : TypedTLA.Expr) : CertifiedRun.Claim :=
  ⟨key p,0,p.pathSpan.lo,p.pathSpan.hi,i,e⟩

def inventoryAt (rs : List Frame.Ref) (es : List TypedTLA.Expr) (i : Nat) :=
  ((rs.zipIdx i).zip es).map fun ((p,j),e) => claimAt p j e

/-- Consume one successful production predicate per reference. Both
    lists end together, even when a name occurs more than once. -/
theorem collect {s : St} {S : TypedTLA.Ty} {rs : List Frame.Ref} {ps}
    (pred : (rs.map Frame.Ref.expr).mapM (Tr.statePred s S) = .ok ps)
    (f : Tr.SExpr × Nat → Except String CertifiedRun.Claim)
    (item : ∀ p ∈ rs, ∀ j a, Tr.statePred s S p.expr = .ok a →
      f (p.expr,j) = .ok (claimAt p j a.e)) (i : Nat) :
    ((rs.map Frame.Ref.expr).zipIdx i).mapM f = .ok (inventoryAt rs (ps.map (·.e)) i) ∧
    ps.length = rs.length := by
  induction rs generalizing i ps with
  | nil =>
    simp only [List.map_nil,List.mapM_nil,pure,Except.pure] at pred
    cases Except.ok.inj pred
    exact ⟨rfl,rfl⟩
  | cons p rs ih =>
    rw [List.map_cons,List.mapM_cons] at pred
    cases one : Tr.statePred s S p.expr with
    | error err => rw [one] at pred; contradiction
    | ok a =>
      rw [one] at pred
      cases rest : (rs.map Frame.Ref.expr).mapM (Tr.statePred s S) with
      | error err => rw [rest] at pred; contradiction
      | ok tail =>
        rw [rest] at pred
        cases Except.ok.inj pred
        obtain ⟨hit,len⟩ := ih rest (fun r hm => item r (.tail _ hm)) (i+1)
        rw [List.map_cons,List.zipIdx_cons,List.mapM_cons,item p (.head _) i a one,hit]
        exact ⟨by simp only [inventoryAt,List.zipIdx_cons,List.map_cons,List.zip_cons_cons,
          Bind.bind,Except.bind,pure,Except.pure],congrArg Nat.succ len⟩

def claimsAt := inventoryAt header.invs capture.2.1.invs 0

theorem claims {t : Tr.TFull} (ty : t.model.S = layout) :
    CertifiedRun.claims recordedState t = .ok claimsAt ∧
    capture.2.1.invs.length = header.invs.length := by
  obtain ⟨ps,pred,eq⟩ := parts.2.2
  have written : CertifiedRun.refs recordedState "invariants" =
      header.invs.map Frame.Ref.expr := minimal.2.2.1
  unfold CertifiedRun.claims claimsAt
  have zero : CertifiedRun.generated recordedState = .ok [] := noOffset log reads
  rw [zero,written,ty,← eq]
  rw [List.length_map]
  simp only [Bind.bind,Except.bind,List.length_nil,Nat.zero_add]
  refine collect pred _ ?_ 0
  intro p mem i a hit
  obtain ⟨m,_,_,resolved⟩ := resolution log
    (p := p) (.tail _ (.tail _ mem))
  have found : CertifiedRun.resolve recordedState p.expr = .ok (m.2,0,key p) := resolved
  simp only [found,hit,pure,Except.pure]
  rfl

#print axioms claims
run_cmd Induction.audit ``claims

def admitted := (_root_.Scope.admitted limits capture.1.graph capture.1.call).get
  (by decide +kernel)

def produced := (Machine.produce capture.1.graph capture.1.id.model).get
  (by decide +kernel)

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

/-- Check the untouched inputs and require each corruption to fail at
    its own gate. None of the controls reruns the recording checker. -/
def AlignmentCases (f : List Request → CertifiedRun.Sites → _root_.Scope.Binding → Except String Unit) :
    Prop :=
  let rs := capture.1.requests
  let sites := capture.1.sites
  f rs sites admitted = .ok () ∧
  f (rs.map fun q => {q with occurrence := q.occurrence + 1}) sites admitted =
    .error "declaration mismatch at request 0" ∧
  f rs {sites with actions := #[]} admitted = .error "behavior mismatch" ∧
  f rs {sites with fns := #[]} admitted = .error "declaration mismatch at request 0" ∧
  f rs sites {admitted with slots := admitted.slots.map fun _ => .generated} =
    .error "source occurrence or slot mismatch at request 0" ∧
  f (rs ++ rs) sites admitted = .error "incomplete translated inventory"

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
  have hb : b = admitted := _root_.Scope.bound_unique bound (Option.some_get _).symm
  have hc : c = produced := Option.some.inj (ok.symm.trans (Option.some_get _).symm)
  subst b c
  exact (alignment desc).1

theorem established : Established capture.1 capture.2.2 := by
  obtain ⟨t,full,desc⟩ := translation
  exact finish plainResidual passedState full (noEffects log _ _) desc.same (inventory desc)

#print axioms established
run_cmd Induction.audit ``established

end F0029.RustSearch.Kernel
