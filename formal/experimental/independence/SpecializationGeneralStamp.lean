import SpecializationGeneralSignature

/-! Process an arbitrary list of matching inherent methods. Occupied
callable keys are excluded by the source collision condition. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

def Spec.jobs (r : Spec) (i : Nat) (ds : List Decl) := ds.map fun f => Job.mk r f i
def Spec.work (r : Spec) (i : Nat) := r.jobs i r.owner.methods

def book (s t : St) := {s with callables := t.callables,fnDefs := t.fnDefs,pending := t.pending}

def install (s : St) (js : List Job) := book s (js.foldl Job.install s)

theorem book_fold (s t : St) (js : List Job) :
    js.foldl Job.install (book s t) = book s (js.foldl Job.install t) := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih => exact ih (Job.install t j)

theorem install_eq (s : St) (js : List Job) :
    install s js = js.foldl Job.install s :=
  (book_fold s s js).symm

variable {s : St} {r : Spec} {i : Nat}

def Vacant (s : St) (ks : List String) := ∀ k ∈ ks, s.callables.get? k = none

theorem methodsLoop {f : FnItem → Unit → M (ForInStep Unit)}
    (step : ∀ (d : Decl) (t : St), Builtins t → t.tySubst = r.sub → t.cur = r.unit →
      t.callables.get? (r.key d) = none →
      (f d.fn ()).run t = .ok (.yield (),Job.install t ⟨r,d,i⟩))
    (ds : List Decl) (h : Builtins s) (sub : s.tySubst = r.sub) (u : s.cur = r.unit)
    (nd : (ds.map r.key).Nodup) (fresh : Vacant s (ds.map r.key)) :
    (forIn (ds.map Decl.fn) () f).run s = .ok ((),(r.jobs i ds).foldl Job.install s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,List.forIn_cons]
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons] at fresh
    refine Chain.afterRun (step d s h sub u (fresh _ List.mem_cons_self)) ?_
    let t := Job.install s ⟨r,d,i⟩
    refine ih (s := t) ⟨h.structs,h.types,h.subst⟩ sub u nd.2 ?_
    intro k hk
    have ne : r.key d ≠ k := fun e => nd.1 (e.symm ▸ hk)
    simp only [t,Job.install,Job.declare,Job.key,Std.HashMap.get?_insert,beq_iff_eq,
      ne,↓reduceIte]
    exact fresh _ (List.mem_cons_of_mem _ hk)

theorem self_ok {α} {t : St} {a : α} {m : Check.M α} {ty : Option Ty}
    (ok : m.run {s with selfTy? := ty} = .ok (a,t)) :
    (withSelfTy ty m).run s = .ok (a,{t with selfTy? := s.selfTy?}) := by
  simp only [withSelfTy,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind]
  rw [catch_ok _ ok]
  rfl

theorem stamp (name : s.types[i]!.name = r.name)
    (h : Builtins {s with cur := r.unit,tySubst := r.sub})
    (nd : (r.owner.methods.map r.key).Nodup)
    (fresh : Vacant s (r.owner.methods.map r.key)) (d : Nat) :
    (stampImplAt (d+4) r.unit r.owner.impl (.def_ i) r.sub).run s =
      .ok ((),install s (r.work i)) := by
  rw [stampImplAt.eq_def]
  have shown : (showTy (.def_ i)).run s = .ok (r.name,s) := by
    simp only [showTy,defOf,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,name]
    rfl
  refine Chain.afterRun shown ?_
  let t := {s with cur := r.unit,tySubst := r.sub,selfTy? := some (.def_ i)}
  have hb : Builtins t := ⟨h.structs,h.types,h.subst⟩
  refine inUnit_ok (t := {install s (r.work i) with cur := r.unit}) ?_
  refine subst_ok (t := {install s (r.work i) with cur := r.unit,tySubst := r.sub}) ?_
  refine self_ok (t := book t ((r.work i).foldl Job.install s)) ?_
  rw [← book_fold]
  refine Chain.afterRun (methodsLoop (s := t) (i := i) ?_ r.owner.methods hb rfl rfl nd fresh) rfl
  intro f z hz sub u free
  refine Chain.afterRun (v := z) (z := z) rfl ?_
  have miss := missing free
  simp only [Spec.key,Decl.fn,ident] at miss ⊢
  simp only [miss,Bool.false_eq_true,↓reduceIte]
  exact Chain.afterRun (Job.check ⟨r,f,i⟩ hz sub u d) rfl

end Independence.General
