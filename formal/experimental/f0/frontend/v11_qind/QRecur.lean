import QFall

namespace F0.V11.QInd
open Sym Progress
variable {b : Box} {p : Program} {f : Fairness} {a : Plan} {j : JudgedTwo}

theorem released {path k v} (ok : releases b f path k = true) (inside : b.Inside v)
    (ne : values path v ≠ []) :
    Enabled f k v ∧ ∀ w, f.Takes k v w → values path w = [] := by
  obtain ⟨ρ, sat, rfl⟩ := inside
  obtain ⟨c, sc, pass⟩ := verified sat ok
  cases eq : contents c path b.shape <;> rw [eq] at pass <;> try cases pass
  rw [contents_sound sc eq] at ne
  rw [Sx.bind, ite_eq_right (fun h => ne (List.isEmpty_iff.mp h))] at pass
  split at pass <;> try contradiction
  case h_3 => cases pass
  rename_i w ws act
  refine achieves (Q := fun v => values path v = []) sc act (by rwa [contents_sound sc eq]) ?_
  intro u mem
  have empty := every_mem pass u mem
  cases eu : contents c path u <;> rw [eu] at empty <;> try cases empty
  rw [contents_sound sc eu]
  exact List.isEmpty_iff.mp (Sx.ok.inj empty)

theorem released_often {path k σ} (valid : Valid b p f) (beh : p.Behaves σ) (fair : f.Fair σ)
    (m : k ∈ f.clauses) (ok : releases b f path k = true) (n : Nat) :
    ∃ i, n ≤ i ∧ values path (σ i) = [] := by
  have r : Ranked p f k b.Inside (fun v => values path v = []) (fun _ => 0) :=
    ⟨m, fun _ i ne => (released ok i ne).1,
      fun v i _ w step => .inr ⟨valid.step v i w step,Nat.le_refl _⟩,
      fun _ i ne w _ takes => .inl ((released ok i ne).2 _ takes)⟩
  exact r.eventually beh.2 fair (valid.reached (behaves_reached beh n))

theorem vacant_of {c ρ x clear} {hs : List Holder} (sat : Cube.Sat c ρ)
    (off : ∀ h ∈ hs, ¬ held x h.1 (b.shape.inst ρ))
    (eq : vacant b c x hs = .ok clear) : clear = true := by
  induction hs with
  | nil => exact (Sx.ok.inj eq).symm
  | cons h hs ih =>
    rw [vacant, every] at eq
    cases e : contents c h.1 b.shape <;> rw [e] at eq <;> try cases eq
    rename_i vs
    have absent := off h List.mem_cons_self
    rw [held, contents_sound sat e] at absent
    have no : mem x vs = false := by
      cases same : mem x vs with
      | false => rfl
      | true => exact False.elim (absent (mem_iff.mp same))
    simp only [Sx.bind, no, Bool.not_false, ite_true] at eq
    exact ih (fun h hm => off h (List.mem_cons_of_mem _ hm)) eq

theorem opens_sound {k t path hs x v} (valid : Valid b p f) (inside : b.Inside v)
    (m : k ∈ f.clauses) (mt : t ∈ b.fair f k) (ok : opens b f path hs x t = true)
    (member : x ∈ values path v) (off : ∀ h ∈ hs, ¬ held x h.1 v) : Enabled f k v := by
  obtain ⟨ρ, sat, rfl⟩ := inside
  obtain ⟨c, sc, pass⟩ := verified sat ok
  cases eb : contents c path b.shape <;> rw [eb] at pass <;> try cases pass
  rw [contents_sound sc eb] at member
  simp only [Sx.bind, mem_iff.mpr member, Bool.not_true, Bool.false_eq_true, ite_false] at pass
  cases vacant_ : vacant b c x hs <;> rw [vacant_] at pass <;> try cases pass
  simp only [vacant_of sc off vacant_, Bool.not_true, Bool.false_eq_true, ite_false] at pass
  split at pass <;> try contradiction
  case h_3 => cases pass
  rename_i w ws act
  cases ew : contents c path w <;> rw [ew] at pass <;> try cases pass
  have ne : b.shape.inst ρ ≠ w.inst ρ := by
    intro eq
    have low : (values path (w.inst ρ)).length < (values path (b.shape.inst ρ)).length := by
      rw [contents_sound sc eb, contents_sound sc ew]
      exact of_decide_eq_true (Sx.ok.inj pass)
    rw [eq] at low
    exact (Nat.lt_irrefl _ low)
  obtain ⟨us, ran, _⟩ := valid.acts _ ⟨ρ,sat,rfl⟩ k m
  unfold Fairness.changes at ran
  rw [← jobs_eq] at ran
  generalize eq : runs (Job.exec f.table ρ) (jobs f.table k.act b.shape) = r at ran
  cases r with
  | gap => cases ran
  | done vs fault =>
    cases fault <;> cases ran
    have found : w.inst ρ ∈ vs := member_of_runs (Job.exactly sc act) List.mem_cons_self eq mt
    have taken : f.Takes k (b.shape.inst ρ) (w.inst ρ) := by
      unfold Fairness.Takes Fairness.changes
      rw [← jobs_eq]
      rw [eq, Run.whole]
      refine ⟨_, rfl, List.mem_filter.mpr ⟨found, ?_⟩⟩
      cases same : (b.shape.inst ρ).same (w.inst ρ) with
      | false => rfl
      | true => exact False.elim (ne (same_iff.mp same))
    obtain ⟨zs, act, in_⟩ := taken
    cases zs with
    | nil => cases in_
    | cons u us => exact ⟨u, us, act⟩

end F0.V11.QInd
