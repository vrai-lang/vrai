import QWindows

namespace F0.V11.QInd
open Sym
variable {b : Box} {a : Plan} {p : Program} {f : Fairness} {j : JudgedTwo}

theorem unchanged_sound {c ρ w path} (sat : Cube.Sat c ρ) (h : unchanged b c w path = true) :
    values path (w.inst ρ) = values path (b.shape.inst ρ) := by
  unfold unchanged at h
  split at h <;> try contradiction
  rename_i _ _ v u
  rw [values, values, selected sat u, selected sat v, equal_sound sat h]

theorem decreases_sound {c ρ w path strict} (sat : Cube.Sat c ρ)
    (h : decreases b c w path strict = true) (ne : values path (b.shape.inst ρ) ≠ []) :
    (strict = false ∧ values path (w.inst ρ) = values path (b.shape.inst ρ)) ∨
    (values path (w.inst ρ)).length < (values path (b.shape.inst ρ)).length := by
  rcases Bool.or_eq_true_iff.mp h with same | check
  · obtain ⟨loose, eq⟩ := Bool.and_eq_true_iff.mp same
    exact .inl ⟨by simpa using loose, unchanged_sound sat eq⟩
  obtain ⟨d, sd, pass⟩ := verified sat check
  cases eb : contents d path b.shape <;> rw [eb] at pass <;> try cases pass
  rename_i xs
  have before := contents_sound sd eb
  rw [before] at ne ⊢
  rw [Sx.bind, ite_eq_right (fun emp => ne (List.isEmpty_iff.mp emp))] at pass
  cases ew : contents d path w <;> rw [ew] at pass <;> try cases pass
  rw [contents_sound sd ew]
  rcases Bool.or_eq_true_iff.mp (Sx.ok.inj pass) with lt | same
  · exact .inr (of_decide_eq_true lt)
  obtain ⟨loose, eq⟩ := Bool.and_eq_true_iff.mp same
  exact .inl ⟨by simpa using loose, of_decide_eq_true eq⟩

theorem vacant_sound {c ρ x hs} (sat : Cube.Sat c ρ) (yes : vacant b c x hs = .ok true) :
    ∀ h ∈ hs, ¬ held x h.1 (b.shape.inst ρ) := by
  intro h m
  have empty := every_mem yes h m
  cases eq : contents c h.1 b.shape <;> rw [eq] at empty <;> try cases empty
  rw [held, contents_sound sat eq]
  intro present
  rw [Sx.bind, mem_iff.mpr present] at empty
  cases empty

theorem exclusive_sound {c ρ w h hs} (sat : Cube.Sat c ρ) (yes : exclusive b hs c w h = true)
    (x : V) (busy : ∃ g ∈ hs, held x g.1 (b.shape.inst ρ)) :
    held x h.1 (w.inst ρ) → held x h.1 (b.shape.inst ρ) := by
  unfold held
  rcases Bool.or_eq_true_iff.mp yes with same | check
  · rw [unchanged_sound sat same]; exact id
  obtain ⟨d, sd, pass⟩ := verified sat check
  cases eb : contents d h.1 b.shape <;> rw [eb] at pass <;> try cases pass
  rename_i xs
  rw [Sx.bind] at pass
  cases ew : contents d h.1 w <;> rw [ew] at pass <;> try cases pass
  rw [contents_sound sd eb, contents_sound sd ew]
  intro comes
  apply Classical.byContradiction
  intro absent
  have fresh := every_mem pass x comes
  rw [ite_eq_right (fun h => absent (mem_iff.mp h))] at fresh
  obtain ⟨g, m, on⟩ := busy
  exact vacant_sound sd fresh g m on

/-- Transfer postconditions from the very same symbolic executions that
show closure and legality. -/
theorem step_extra {e : Extra} {v w} {Q : V → V → Prop}
    (valid : Valid b p f) (kept : (b.next p).all (b.kept p j e) = true)
    (post : ∀ {c ρ u}, Cube.Sat c ρ → e.step c u = true → Q (b.shape.inst ρ) (u.inst ρ))
    (inside : b.Inside v) (edge : w ∈ p.edges v) : Q v w := by
  obtain ⟨ρ,sat,rfl⟩ := inside
  obtain ⟨ws, ran, _, eq⟩ := valid.edges ρ sat
  rw [eq] at edge
  have good : Good (runs (Job.exec p.prog ρ) (b.next p)) (Q (b.shape.inst ρ)) := by
    apply good_runs
    intro t mem
    obtain ⟨c, sc, pass⟩ := verified sat (List.all_eq_true.mp kept t mem)
    apply after_sound sc pass
    exact fun u h => post sc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Sx.ok.inj h)).1).2
  obtain ⟨_, r, each⟩ := good
  cases r.symm.trans ran
  exact each _ (mem_dedup.mp edge)

theorem fair_extra {e : Extra} {v w k} {Q : V → V → Prop}
    (legal : (b.fairJobs f).all (b.legal p f e) = true) (m : k ∈ f.clauses)
    (post : ∀ {c ρ u}, Cube.Sat c ρ → e.fair k c u = true → Q (b.shape.inst ρ) (u.inst ρ))
    (inside : b.Inside v) (takes : f.Takes k v w) : Q v w := by
  obtain ⟨ρ,sat,rfl⟩ := inside
  have good : Good (runs (Job.exec f.table ρ) (b.fair f k)) (Q (b.shape.inst ρ)) := by
    apply good_runs
    intro t mem
    obtain ⟨c, sc, pass⟩ := verified sat (List.all_eq_true.mp legal (k,t)
      (List.mem_flatMap.mpr ⟨k,m,List.mem_map_of_mem mem⟩))
    apply after_sound sc pass
    exact fun u h => post sc (Bool.and_eq_true_iff.mp (Sx.ok.inj h)).2
  obtain ⟨_, r, each⟩ := good
  rw [Box.fair, jobs_eq] at r
  obtain ⟨_, eq, mem⟩ := takes
  rw [Fairness.changes, r, Run.whole] at eq
  cases eq
  exact each _ (List.mem_filter.mp mem).1

end F0.V11.QInd
