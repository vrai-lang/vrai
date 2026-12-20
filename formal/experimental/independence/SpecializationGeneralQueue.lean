import SpecializationGeneralBook

/-! Induct over the stream of actual requests. Cache reads may extend
the ordinary tables at any prefix, including before a fresh allocation. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {a : Call → Prop} {s t : St} {p : Plan} {q : Call}

theorem Extends.prior (x : Extends s t q) {y : Call} (h : y.reads s) : y.reads t := by
  intro lo sp hi eq
  exact ⟨x.keep _ (h lo sp hi eq).1,x.keep _ (h lo sp hi eq).2⟩

theorem enqueue (w : Inputs c a) (valid : a q) (sound : p.Sound c a)
    (h : Realizes c p s) :
    ∃ z, (c.request q).enqueue.run s = .ok ((),z) ∧
      Realizes c (p.next (c.spec q)) z ∧ q.reads z ∧
      (∀ y : Call, y.reads s → y.reads z) ∧ SameBounds z (q.replay s) := by
  have v := w.valid _ valid
  cases lookup : p.seen.lookup (c.spec q).id with
  | some ty =>
    obtain ⟨i,hi,rfl⟩ := sound.slots _ _ lookup
    obtain ⟨t,x,run⟩ := h.ready.hit w.well v
      (by rw [h.seen]; exact lookup) ((h.done i).mpr hi)
    refine ⟨_,run,?_,x.current,fun _ => x.prior,x.raw⟩
    simpa [Plan.next,lookup] using h.renew x
  | none =>
    obtain ⟨t,x,run⟩ := h.ready.miss w.well v (by rw [h.seen]; exact lookup)
    have pre := h.renew x
    have unused : (refresh s t).types.size ∉ (refresh s t).monoDone := by
      rw [pre.done,pre.count]
      exact Nat.lt_irrefl _
    have vacant : Vacant (refresh s t) ((c.spec q).owner.methods.map (c.spec q).key) := by
      intro k hk
      exact pre.jobs.free _ fun old => sound.disjoint w valid lookup _ old _ hk rfl
    have next := ensure v w.well pre.ready.reg unused
      (nodupKeys _ (w.well.methods _ v.2.1)) vacant (checkDepth-5)
    refine ⟨_,run.trans next,?_,x.current,fun _ prior => x.prior prior,x.raw⟩
    simpa [Plan.next,lookup] using pre.extend _ (sound.add w valid lookup).unique

theorem queue_snoc (c : Catalog) (xs : List Call) (q : Call) (s t : St)
    (before : c.batch.queue xs = .ok s) (step : (c.request q).enqueue.run s = .ok ((),t)) :
    c.batch.queue (xs ++ [q]) = .ok t := by
  have app : c.batch.queue (xs ++ [q]) =
      (c.batch.queue xs >>= fun z => c.batch.step z q) := by
    simp only [Batch.queue,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,
      bind_pure,bind_assoc]
  rw [app,before,bindOk]
  change ((c.request q).enqueue.run s).map Prod.snd = _
  rw [step]
  rfl

/-- All schedules, including duplicates and syntactically different
calls with the same resolved arguments. The resource test comes later. -/
theorem Inputs.queue (w : Inputs c a) (xs : List Call) (valid : All a xs) :
    ∃ s, c.batch.queue xs = .ok s ∧ Realizes c (c.plan xs) s ∧ ∀ q ∈ xs, q.reads s := by
  induction xs using snoc with
  | nil =>
    refine ⟨c.declared,?_,declared c,by simp⟩
    simp only [Catalog.batch,Batch.queue,w.well.declarations]
    rfl
  | step xs q ih =>
    obtain ⟨s,run,h,reads⟩ := ih valid.init
    obtain ⟨t,step,next,current,prior,_⟩ :=
      enqueue w valid.last (w.planned xs valid.init).1 h
    rw [Catalog.plan_snoc]
    refine ⟨t,queue_snoc _ _ _ _ _ run step,next,?_⟩
    intro y hy
    rcases List.mem_append.mp hy with old|new
    · exact prior y (reads y old)
    · obtain rfl := List.mem_singleton.mp new
      exact current

end Independence.General
