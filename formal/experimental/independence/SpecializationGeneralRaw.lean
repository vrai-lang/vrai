import SpecializationGeneralAgreement

/-! Cache hits and provenance of raw shared-table entries. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {s t z : St} {a : Call → Prop} {c : Catalog} {xs : List Call} {p q : Call}

theorem SameBounds.trans (h : SameBounds s t) (g : SameBounds t z) : SameBounds s z :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem BoundRead.noWrite {b : Endpoint} (h : BoundRead s b) : SameBounds (write s b) s := by
  obtain ⟨hn,he⟩ := h
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp he
  simp only [SameBounds,write,Std.HashMap.contains_eq_isSome_getElem?,
    ← Std.HashMap.get?_eq_getElem?,hn,hv,Option.isSome_some,↓reduceIte,and_self]

theorem Call.reads.noWrite (h : q.reads s) : SameBounds (q.replay s) s := by
  unfold Call.replay
  split
  next lo sp hi eq =>
    let u := {s with cur := q.caller}
    obtain ⟨l,r⟩ := h lo sp hi eq
    exact ((show BoundRead u hi from r).keep (lower lo sp)).noWrite.trans
      (show BoundRead u (lower lo sp) from l).noWrite
  · exact ⟨rfl,rfl⟩

/-- Even across units and different spellings, a resolved hit only
updates the ordinary expression log and ordinary span table. -/
theorem Inputs.cached (w : Inputs c a) (valid : All a xs) (old : p ∈ xs) (new : a q)
    (same : (c.spec p).id = (c.spec q).id) :
    ∃ s t, c.batch.queue xs = .ok s ∧ c.batch.queue (xs ++ [q]) = .ok t ∧
      t = {s with typed := t.typed,tyAt := t.tyAt} := by
  obtain ⟨s,run,h,reads⟩ := w.queue xs valid
  obtain ⟨sound,slots⟩ := w.planned xs valid
  obtain ⟨ty,hit⟩ := Option.isSome_iff_exists.mp
    ((slots (c.spec q).id).mpr ⟨p,old,same.symm⟩)
  obtain ⟨i,hi,rfl⟩ := sound.slots _ _ hit
  have vq := w.valid q new
  have vp := w.valid p (valid p old)
  obtain ⟨t,x,step⟩ := h.ready.hit w.well vq
    (by rw [h.seen]; exact hit) ((h.done i).mpr hi)
  have prior := (reads p old).alias vq vp (w.well.resolved vq vp same.symm)
  obtain ⟨hn,he⟩ := x.raw.trans prior.noWrite
  refine ⟨_,_,run,queue_snoc _ _ _ _ _ run step,?_⟩
  simp only [refresh] at hn he ⊢
  rw [hn,he]

/-- Each first writer was an endpoint from the admitted vocabulary.
Record which roles it could have had, even after other jobs drain. -/
def Source (a : Call → Prop) (b : Endpoint) :=
  ∃ q, a q ∧ ∃ lo sp hi, q.extra = some (.interval lo sp hi) ∧
    (b = lower lo sp ∨ b = hi)

def Origins (a : Call → Prop) (s : St) :=
  ∀ k v, s.boundExprs.get? k = some v →
    ∃ b, Source a b ∧ k = b.key ∧ ∃ u, v = (b.expr,u,b.exclusive)

theorem Origins.write (h : Origins a s) {b : Endpoint} (src : Source a b) :
    Origins a (General.write s b) := by
  intro k v
  simp only [General.write]
  split
  · exact h k v
  · rw [Std.HashMap.get?_insert]
    split
    next eq =>
      intro hv
      cases hv
      exact ⟨b,src,(beq_iff_eq.mp eq).symm,_,rfl⟩
    · exact h k v

theorem Origins.replay (h : Origins a s) (hq : a q) : Origins a (q.replay s) := by
  unfold Call.replay
  split
  next lo sp hi eq =>
    have here : Origins a {s with cur := q.caller} := h
    exact (here.write ⟨q,hq,lo,sp,hi,eq,.inl rfl⟩).write ⟨q,hq,lo,sp,hi,eq,.inr rfl⟩
  · exact h

theorem Inputs.origins (w : Inputs c a) (valid : All a xs)
    (queued : c.batch.queue xs = .ok s) : Origins a s := by
  induction xs using snoc generalizing s with
  | nil =>
    simp only [Catalog.batch,Batch.queue,w.well.declarations] at queued
    change Except.ok c.declared = _ at queued
    cases queued
    intro k v
    change (∅ : Std.HashMap String Entry).get? k = some v → _
    simp
  | step xs q ih =>
    obtain ⟨t,before,h,_⟩ := w.queue xs valid.init
    obtain ⟨z,step,_,_,_,raw⟩ := enqueue w valid.last (w.planned xs valid.init).1 h
    rw [queue_snoc _ _ _ _ _ before step] at queued
    cases queued
    intro k v
    rw [raw.2]
    exact ((ih valid.init before).replay valid.last) k v

open Independence.Body

/-- The outside context used by range translation has no method key.
All queued methods have at least the two characters of the separator. -/
theorem Job.nonempty (j : Job) : j.key ≠ "" := by
  intro eq
  simp [Job.key,Spec.key] at eq
  exact absurd eq.1.2 (by decide)

theorem Work.frame {js : List Job} (h : Work js s z) (on_ : s.record = true)
    (ready : ∀ j ∈ js, Admits j.spec j.decl ∧ j.Listed s) :
    z.boundExprs = s.boundExprs ∧ z.tyAt = s.tyAt ∧ Same "" z s := by
  induction h with
  | nil => exact ⟨rfl,rfl,Same.refl _ _⟩
  | @cons j js s t z _ step _ ih =>
    obtain ⟨⟨_,_,ty,events,checked,_⟩,listed⟩ := ready j List.mem_cons_self
    have ok : CheckedBody j ty events := checked
    let u := {s with pending := js.map Job.pending}
    rw [ok.execute (s := u) listed on_] at step
    cases step
    have other := run_foreign j.nonempty (j.active u) events
    have eq : Same "" (j.out u events) s :=
      ⟨rfl,rfl,other.types,other.paths,other.wants,rfl⟩
    obtain ⟨raw,lits,back⟩ := ih on_ (fun k hk => ready k (List.mem_cons_of_mem _ hk))
    exact ⟨raw,lits,back.trans eq⟩

/-- Recover the ordinary context of a complete check, including the
fallback reads that an outside translation uses for a bound expression. -/
theorem Selectors.origins (w : Selectors c a) (valid : All a xs) (room : c.Fits xs)
    (checked : c.batch.check xs = .ok z) :
    Origins a z ∧ ∃ s, Ordinary s ∧ Blank s ∧ z.tyAt = s.tyAt ∧ Same "" z s := by
  obtain ⟨s,t,queue,drain,_⟩ := w.work xs valid
  rw [Batch.check,queue] at checked
  change Batch.finish s = _ at checked
  have n : (c.plan xs).jobs.length + 1 ≤ checkDepth := room
  simp only [drain.finish,n,↓reduceIte] at checked
  cases checked
  obtain ⟨u,run,real,_⟩ := w.queue xs valid
  rw [queue] at run
  cases run
  have ready : ∀ j ∈ (c.plan xs).jobs, Admits j.spec j.decl ∧ j.Listed s := by
    intro j hj
    obtain ⟨q,hq,eq,hf⟩ := ((w.planned xs valid).1.origin j hj).1
    refine ⟨?_,real.jobs.signatures j hj⟩
    rw [eq] at hf ⊢
    exact w.bodies q hq j.decl hf
  obtain ⟨raw,lits,back⟩ := drain.frame real.ready.ordinary.record ready
  refine ⟨?_,s,real.ready.ordinary,real.blank,lits,back⟩
  intro k v
  rw [raw]
  exact w.toInputs.origins valid queue k v

end Independence.General
