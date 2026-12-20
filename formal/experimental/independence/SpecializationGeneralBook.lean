import SpecializationGeneralPlan

/-! Queue, callable signatures and source definitions move together.
No allocation step can write a method's expression recording. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

def Job.Listed (j : Job) (s : St) :=
  s.callables.get? j.key = some j.signature ∧
    s.fnDefs.get? j.key = some (j.decl.fn,j.spec.unit)

structure Book (s : St) (js : List Job) : Prop where
  pending : s.pending = js.map Job.pending
  signatures : ∀ j ∈ js, j.Listed s
  free : ∀ k, k ∉ js.map Job.key → s.callables.get? k = none

variable {s t : St} {js : List Job} {c : Catalog} {p : Plan} {q : Call}

theorem Book.snoc (b : Book s js) (j : Job) (fresh : j.key ∉ js.map Job.key) :
    Book (Job.install s j) (js ++ [j]) := by
  constructor
  · simp [Job.install,b.pending]
  · intro x hx
    rcases List.mem_append.mp hx with old|new
    · have ne : j.key ≠ x.key := fun e => fresh (e.symm ▸ List.mem_map_of_mem old)
      obtain ⟨sig,fn⟩ := b.signatures x old
      simp only [Job.Listed,Job.install,Job.declare,Std.HashMap.get?_insert,
        beq_iff_eq,ne,↓reduceIte,sig,fn,and_self]
    · obtain rfl := List.mem_singleton.mp new
      simp only [Job.Listed,Job.install,Job.declare,Std.HashMap.get?_insert,
        beq_self_eq_true,↓reduceIte,and_self]
  · intro k absent
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,
      List.mem_singleton,not_or] at absent
    simp only [Job.install,Job.declare,Std.HashMap.get?_insert,beq_iff_eq,
      Ne.symm absent.2,↓reduceIte]
    exact b.free _ absent.1

theorem Book.append (b : Book s js) (xs : List Job)
    (nd : ((js ++ xs).map Job.key).Nodup) : Book (install s xs) (js ++ xs) := by
  rw [install_eq]
  induction xs generalizing js s with
  | nil => simpa using b
  | cons j xs ih =>
    rw [← List.singleton_append,← List.append_assoc] at nd ⊢
    have fresh : j.key ∉ js.map Job.key := by
      rw [List.map_append,List.nodup_append] at nd
      have old := nd.1
      rw [List.map_append,List.nodup_append] at old
      intro e
      exact old.2.2 _ e _ (by simp) rfl
    exact ih (b.snoc j fresh) nd

/-- At the allocation boundary these are still empty. The unqualified
span type table may already contain integer endpoints. -/
structure Blank (s : St) : Prop where
  types : s.monoTy = ∅
  paths : s.monoRes = ∅
  wants : s.monoWant = ∅
  fallback : s.wantAt = ∅

structure Realizes (c : Catalog) (p : Plan) (s : St) : Prop where
  ready : Ready c s
  blank : Blank s
  count : s.types.size = p.count
  seen : s.monoTypes = p.seen
  done : ∀ i, i ∈ s.monoDone ↔ i < p.count
  jobs : Book s p.jobs

theorem declared (c : Catalog) : Realizes c {} c.declared := by
  refine ⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,?_⟩,⟨?_,?_⟩,rfl⟩,
    ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,⟨rfl,?_,?_⟩⟩ <;>
    simp [Catalog.declared,Catalog.methods,Catalog.types,Catalog.initial]

theorem Realizes.renew (h : Realizes c p s) (x : Extends s (refresh s t) q) :
    Realizes c p (refresh s t) :=
  ⟨h.ready.renew x,⟨h.blank.types,h.blank.paths,h.blank.wants,h.blank.fallback⟩,
   h.count,h.seen,h.done,⟨h.jobs.pending,h.jobs.signatures,h.jobs.free⟩⟩

theorem Realizes.extend (h : Realizes c p s) (r : Spec)
    (nd : ((p.add r).jobs.map Job.key).Nodup) :
    Realizes c (p.add r) (General.extend s r) := by
  have b : Book (mark s r) p.jobs := ⟨h.jobs.pending,h.jobs.signatures,h.jobs.free⟩
  obtain ⟨⟨u,k,m,g⟩,⟨on_,plain,synth,lit⟩,⟨names,entries⟩,sub⟩ := h.ready
  refine ⟨⟨⟨u,k,m,g⟩,⟨on_,plain,synth,lit⟩,⟨names,entries⟩,sub⟩,
    ⟨h.blank.types,h.blank.paths,h.blank.wants,h.blank.fallback⟩,?_,?_,?_,?_⟩
  · change (alloc s r).types.size = p.count + 1
    simp [alloc,h.count]
  · change (r.id,Ty.def_ s.types.size) :: s.monoTypes = _
    rw [h.count,h.seen]
    rfl
  · intro i
    change i ∈ s.types.size :: s.monoDone ↔ i < p.count + 1
    rw [List.mem_cons,h.done,h.count]
    omega
  · change Book (install (mark s r) (r.work s.types.size)) (p.jobs ++ r.work p.count)
    rw [h.count]
    exact b.append _ nd

end Independence.General
