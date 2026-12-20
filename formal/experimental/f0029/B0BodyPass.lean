import B0BodyModel

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Family.Decl
open Pipeline.Surface.Tr.Fragment (run_root)

variable {g : Graph} {m : String} {q : Reading} {st : St}

/-- A reference affects the resolution table and its conflict history. -/
theorem folded (st : St) (rs : List Frame.Ref) :
    let last := rs.foldl recordRef st
    last = {st with resAt := last.resAt, resClash := last.resClash} ∧
    (∀ p ∈ rs, (rs.map site).Nodup →
      last.resAt.get? (site p) = some (.fn (Family.Decl.key p))) ∧
    ∀ x ∉ rs.map site, last.resAt.get? x = st.resAt.get? x := by
  induction rs generalizing st with
  | nil => exact ⟨rfl,by simp,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨eq,hit,other⟩ := ih (recordRef st p)
    refine ⟨eq,?_,?_⟩
    · intro r mem nd
      simp only [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp mem with rfl | m
      · exact (other _ nd.1).trans (by simp [recordRef])
      exact hit _ m nd.2
    · intro x hx
      simp only [List.map_cons,List.mem_cons,not_or] at hx
      exact (other x hx.2).trans (by simp [recordRef,Std.HashMap.getElem?_insert,Ne.symm hx.1])

def lastState (q : Reading) (st : St) :=
  ((references q).map Reference.ref).foldl recordRef {st with stateTy := some (.def_ 0)}

theorem ref_hits (spec : SpecB0 g m q) (st : St) :
    ∀ r ∈ references q, (lastState q st).resAt.get? (0,r.path.lo,r.path.hi) =
      some (.fn r.qualified) := by
  have keys := spec.2 ((references q).map Reference.path) (.tail _ (.head _))
  have nd : (((references q).map Reference.ref).map site).Nodup := by
    have inj : Function.Injective (fun y : Nat × Nat => (0,y)) := fun _ _ eq => (Prod.mk.inj eq).2
    have h : (((references q).map Reference.path).map B0.key |>.map fun y => (0,y)).Nodup :=
      keys.map (fun y => (0,y)) (fun _ _ ne eq => ne (inj eq))
    simpa [List.Nodup,Function.comp_def,site,Reference.ref,B0.key] using h
  intro r hr
  exact (folded {st with stateTy := some (.def_ 0)} _).2.1 r.ref (List.mem_map_of_mem hr) nd

def Observed (q : Reading) (st : St) : Prop :=
  st.monoWant = {} ∧ ∀ f ∈ q.source.methods.items, ∀ p ∈ needed f,
    ∀ cx : Pipeline.Surface.Tr.Cx, cx.st = st → cx.key = methodKey q.source f →
      cx.tyAtRec 0 p = some (.def_ 0)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem record_bodies (plain : Plain g m) (spec : SpecB0 g m q) (bound : Within language q) :
    ∃ info last, bodies.run (tableState g q.source true) = .ok (info,last) ∧
      Recorded g q {last with effects := []} ∧ Observed q {last with effects := []} := by
  obtain ⟨rs,decls,h⟩ := spec.1
  obtain ⟨b,covered,run⟩ := all_bodies plain spec bound
  let t := tableState g q.source true
  let u := b.put t
  let v := lastState q u
  have root : Root u := by
    unfold u t
    rw [table_frame]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have c := calls plain spec bound
  have targets : Calls q.source (writtenRefs q) u := ⟨c.init,c.next,c.pred⟩
  have lower : (Check.lowerModel false).run u = .ok (modelInfo (writtenRefs q),v) :=
    targets.lower root ((declared decls).bindings h).written (by unfold u t; rw [table_frame]; rfl)
  have frame : v = {u with stateTy := some (.def_ 0), resAt := v.resAt, resClash := v.resClash} :=
    (folded {u with stateTy := some (.def_ 0)} ((references q).map Reference.ref)).1
  have fresh : u.pending = [] ∧ u.refs = {} ∧ u.wantAt = {} ∧ u.monoWant = {} := by
    unfold u t
    rw [table_frame]; exact ⟨rfl,rfl,rfl,rfl⟩
  have acyclic : Acyclic v := by
    intro x ps r hit
    have empty : edges v x = [] := by
      unfold edges
      rw [show v.refs = {} by rw [frame]; exact fresh.2.1]; simp
    exact ⟨1,by decide,by rw [empty]; rfl⟩
  have out := run_root _ _ _ v root.cur (by rw [frame]; exact root.cur) lower
  have drain := drain_empty v (by rw [frame]; exact fresh.1)
  refine ⟨modelInfo (writtenRefs q),v,?_,?_,?_⟩
  · unfold bodies
    rw [StateT.run_bind,run,ok_bind,StateT.run_bind,first_error_nil,ok_bind]
    dsimp only
    rw [StateT.run_bind,out,ok_bind,StateT.run_bind,drain,ok_bind,StateT.run_bind,
      first_error_nil,ok_bind]
    dsimp only
    rw [StateT.run_bind,mark v acyclic]; rfl
  · rw [frame]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,ref_hits spec u⟩
    change u.wantAt.isEmpty = true
    rw [fresh.2.2.1]; rfl
  · rw [frame]
    refine ⟨fresh.2.2.2,?_⟩
    intro f mem sp hs cx eq key
    rw [Pipeline.Surface.Tr.Cx.tyAtRec,eq,key]
    exact covered f mem sp hs

theorem body_pass : BodyPass := by
  intro g m q plain spec bound
  obtain ⟨i,s,h,r,_⟩ := record_bodies plain spec bound
  exact ⟨i,s,h,r⟩

theorem observed (plain : Plain g m) (spec : SpecB0 g m q) (bound : Within language q)
    (check : checkModel g m true = .ok st) : Observed q st := by
  obtain ⟨rs,decls,h⟩ := spec.1
  obtain ⟨i,s,pass,_,obs⟩ := record_bodies plain spec bound
  rw [(declared decls).checker_bodies plain h,pass] at check
  have eq : {s with effects := []} = st := Except.ok.inj check
  exact eq ▸ obs

run_cmd Induction.audit ``body_pass
run_cmd Induction.audit ``observed
#print axioms body_pass
#print axioms observed

end F0029.B0
