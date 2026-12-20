import SpecializationGeneralRecording

/-! Induct on the whole list of jobs, including several methods on the
same owner. Later jobs cannot change a completed key or a bound read. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

/-- The single-body transition used by drainPending, including the pop.
This relation is derived below, with no fuel assumption. -/
inductive Work : List Job → St → St → Prop where
  | nil (empty : s.pending = []) : Work [] s s
  | cons {j : Job} {js : List Job} {s t z : St}
      (head : s.pending = j.pending :: js.map Job.pending)
      (run : (Independence.Body.lower j.pending).run {s with pending := js.map Job.pending} =
        .ok (none,t))
      (rest : Work js t z) : Work (j :: js) s z

variable {c : Catalog} {a : Call → Prop} {s : St} {js : List Job}

theorem pop (k : String) (s : St) (js : List Job) :
    Same k {s with pending := js.map Job.pending} s :=
  ⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

theorem work (nd : (js.map Job.key).Nodup)
    (pending : s.pending = js.map Job.pending) (on_ : s.record = true)
    (ready : ∀ j ∈ js, Admits j.spec j.decl ∧ j.Listed s ∧ Clean j s) :
    ∃ z, Work js s z ∧ (∀ j ∈ js, Recorded j.spec j.decl z) ∧
      (∀ b, BoundRead s b → BoundRead z b) ∧
      ∀ k, k ∉ js.map Job.key → Same k z s := by
  induction js generalizing s with
  | nil => exact ⟨s,.nil pending,by simp,fun _ h => h,fun k _ => Same.refl k s⟩
  | cons j js ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨ok,listed,clean⟩ := ready j List.mem_cons_self
    obtain ⟨t,run,done,recOn,ps,keep,foreign⟩ :=
      recordOne (s := {s with pending := js.map Job.pending}) ok listed on_ (clean.move (pop j.key s js))
    have other (k : String) (ne : j.key ≠ k) : Same k t s :=
      (foreign k ne).trans (pop k s js)
    have rest : ∀ x ∈ js, Admits x.spec x.decl ∧ x.Listed t ∧ Clean x t := by
      intro x hx
      have eq := other x.key (fun e => nd.1 (e.symm ▸ List.mem_map_of_mem hx))
      obtain ⟨ok',⟨sig,fn⟩,free⟩ := ready x (List.mem_cons_of_mem _ hx)
      exact ⟨ok',⟨eq.sig.trans sig,eq.defn.trans fn⟩,free.move eq⟩
    obtain ⟨z,next,recorded,saved,back⟩ := ih nd.2 ps recOn rest
    refine ⟨z,.cons pending run next,?_,fun b h => saved b (keep b h),?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|old
      · exact done.move (back _ nd.1)
      · exact recorded x old
    · intro k absent
      rw [List.map_cons,List.mem_cons,not_or] at absent
      exact (back k absent.2).trans (other k (Ne.symm absent.1))

theorem Selectors.work (w : Selectors c a) (xs : List Call) (valid : All a xs) :
    ∃ s z, c.batch.queue xs = .ok s ∧ Work (c.plan xs).jobs s z ∧
      ∀ q ∈ xs, q.reads z ∧
        ∀ f ∈ (c.spec q).owner.methods, Recorded (c.spec q) f z := by
  obtain ⟨s,run,real,reads⟩ := w.queue xs valid
  have sound := (w.planned xs valid).1
  have ready : ∀ j ∈ (c.plan xs).jobs, Admits j.spec j.decl ∧ j.Listed s ∧ Clean j s := by
    intro j hj
    obtain ⟨q,hq,eq,hf⟩ := (sound.origin j hj).1
    refine ⟨?_,real.jobs.signatures j hj,Clean.blank real.blank j⟩
    rw [eq] at hf ⊢
    exact w.bodies q hq j.decl hf
  obtain ⟨z,drain,records,saved,_⟩ :=
    General.work sound.unique real.jobs.pending real.ready.ordinary.record ready
  refine ⟨s,z,run,drain,?_⟩
  intro q hq
  constructor
  · intro lo sp hi e
    obtain ⟨l,r⟩ := reads q hq lo sp hi e
    exact ⟨saved _ l,saved _ r⟩
  · intro f hf
    obtain ⟨i,hi⟩ := w.job valid hq f hf
    exact records _ hi

end Independence.General
