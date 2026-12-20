import SpecializationGeneralValidate

/-! A finite source test for every order and repetition of a request
vocabulary. The worst-case pending cost is attained by the vocabulary
itself. Repeated calls cannot consume additional rounds. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {a : Call → Prop} {xs ys qs : List Call}

def Includes (c : Catalog) (ys xs : List Call) :=
  ∀ p ∈ xs, ∃ q ∈ ys, (c.spec p).id = (c.spec q).id

/-- Job keys are monotone under inclusion of resolved tuples, even if
their allocation numbers, callers or bound spellings change. -/
theorem Inputs.keys (w : Inputs c a) (vx : All a xs) (vy : All a ys)
    (inc : Includes c ys xs) :
    (c.plan xs).jobs.map Job.key ⊆ (c.plan ys).jobs.map Job.key := by
  intro k hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  obtain ⟨sound,seen⟩ := w.planned xs vx
  obtain ⟨⟨x,hx,orig,hf⟩,lookup⟩ := sound.origin j hj
  obtain ⟨p,hp,ep⟩ := (seen j.spec.id).mp (by rw [lookup]; rfl)
  obtain ⟨q,hq,eq⟩ := inc p hp
  have same := w.well.resolved (w.valid x hx) (w.valid q (vy _ hq))
    (by rw [← orig,ep,eq])
  have e : j.spec = c.spec q := orig.trans same
  rw [e] at hf
  obtain ⟨i,hi⟩ := w.job vy hq j.decl hf
  exact List.mem_map.mpr ⟨_,hi,by simp only [Job.key,e]⟩

theorem Inputs.capacity (w : Inputs c a) (vx : All a xs) (vy : All a ys)
    (inc : Includes c ys xs) : c.rounds xs ≤ c.rounds ys := by
  have len := (w.planned xs vx).1.unique.length_le_of_subset (w.keys vx vy inc)
  simp only [List.length_map] at len
  exact Nat.add_le_add_right len 1

theorem Inputs.sameRounds (w : Inputs c a) (vx : All a xs) (vy : All a ys)
    (forward : Includes c ys xs) (back : Includes c xs ys) : c.rounds xs = c.rounds ys :=
  Nat.le_antisymm (w.capacity vx vy forward) (w.capacity vy vx back)

/-- A single finite check suffices even for unbounded repetition. -/
structure Accepted (c : Catalog) (qs : List Call) : Prop where
  selectors : Selectors c (fun q => q ∈ qs)
  fits : c.Fits qs

def Infer.withinBudget (c : Catalog) (qs : List Call) :=
  Infer.accepts c qs && decide (c.rounds qs ≤ checkDepth)

theorem Infer.certify (ok : withinBudget c qs = true) : Accepted c qs := by
  rw [withinBudget,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨sound ok.1,ok.2⟩

theorem Accepted.room (ok : Accepted c qs) (sub : xs ⊆ qs) : c.Fits xs :=
  Nat.le_trans (ok.selectors.capacity (xs := xs) (ys := qs) (fun _ h => sub h)
    (fun _ h => h) (fun p h => ⟨p,sub h,rfl⟩)) ok.fits

theorem Accepted.records (ok : Accepted c qs) (sub : xs ⊆ qs) :
    ∃ z, c.batch.check xs = .ok z ∧
      ∀ q ∈ xs, q.reads z ∧ ∀ f ∈ (c.spec q).owner.methods, Recorded (c.spec q) f z :=
  ok.selectors.check (fun _ h => sub h) (ok.room sub)

theorem Accepted.observations (ok : Accepted c qs) (sx : xs ⊆ qs) (sy : ys ⊆ qs)
    {p q : Call} (l : p ∈ xs) (r : q ∈ ys) (same : (c.spec p).id = (c.spec q).id)
    {f : Decl} (hf : f ∈ (c.spec p).owner.methods) (fuel : Nat) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (c.batch.code xs ((c.spec p).key f) fuel) =
      observeCode ρ plug (c.batch.code ys ((c.spec q).key f) fuel) :=
  ok.selectors.observations (fun _ h => sx h) (fun _ h => sy h)
    (ok.room sx) (ok.room sy) l r same hf fuel ρ plug

end Independence.General
