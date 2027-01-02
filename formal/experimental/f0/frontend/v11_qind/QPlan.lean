import QRecur

namespace F0.V11.QInd
open Sym Progress
variable {b : Box} {p : Program} {f : Fairness} {a : Plan} {j : JudgedTwo} {σ : Nat → V}

theorem drained {r : Measure} (ok : a.check b p f j = true) (beh : p.Behaves σ)
    (fair : f.Fair σ) (mr : r ∈ a.measures) (n : Nat) :
    ∃ i, n ≤ i ∧ values r.1 (σ i) = [] := by
  obtain ⟨left, legal⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre, kept⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨setup, supports⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨static, releases_⟩ := Bool.and_eq_true_iff.mp setup
  have valid := ready_sound (Bool.and_eq_true_iff.mp static).1 kept legal
  obtain ⟨domain, helpers⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp supports r mr)
  obtain ⟨k, mk, good⟩ := List.any_eq_true.mp helpers
  obtain ⟨both, witnesses⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨act, strong⟩ := Bool.and_eq_true_iff.mp both
  refine drains beh fair (values r.1) k mk strong ?_ ?_ ?_ n
  · intro v reach ne w edge
    revert ne
    apply step_extra (Q := fun v w => values r.1 v ≠ [] →
        values r.1 w = values r.1 v ∨ (values r.1 w).length < (values r.1 v).length)
      valid kept _ (valid.reached reach) edge
    intro c ρ u sat pass nonempty
    have dec := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 r mr
    exact (decreases_sound sat dec nonempty).imp And.right id
  · intro v reach ne w taken
    revert ne
    apply fair_extra (Q := fun v w => values r.1 v ≠ [] →
        (values r.1 w).length < (values r.1 v).length)
      legal mk _ (valid.reached reach) taken
    intro c ρ u sat pass nonempty
    have dec := List.all_eq_true.mp pass r mr
    simp only [bne, act, Bool.not_true, Bool.false_or] at dec
    exact (decreases_sound sat dec nonempty).resolve_left fun h => by cases h.1
  · intro x appeared
    have occurs : x ∈ r.2.2.map Prod.fst := by
      obtain ⟨v, reach, member⟩ := appeared
      obtain ⟨ρ, sat, rfl⟩ := valid.reached reach
      obtain ⟨c, sc, pass⟩ := verified sat domain
      cases eb : contents c r.1 b.shape <;> rw [eb] at pass <;> try cases pass
      rw [contents_sound sc eb] at member
      exact mem_iff.mp (List.all_eq_true.mp (Sx.ok.inj pass) x member)
    refine ⟨a.holders.map (fun h => held x h.1), ?_, ?_, ?_⟩
    · intro z hz n
      obtain ⟨h,m,rfl⟩ := List.mem_map.mp hz
      obtain ⟨l, ml, pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp releases_ h m)
      obtain ⟨i, le, empty⟩ := released_often valid beh fair ml (Bool.and_eq_true_iff.mp pass).2 n
      exact ⟨i, le, by simp [held, empty]⟩
    · intro i active z hz on
      obtain ⟨h,m,rfl⟩ := List.mem_map.mp hz
      rcases beh.2 i with same | edge
      · rwa [same] at on
      obtain ⟨y, hy, busy⟩ := active
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp hy
      have back : held x g.1 (σ i) → held x h.1 (σ (i+1)) → held x h.1 (σ i) := by
        apply step_extra (Q := fun v w => held x g.1 v → held x h.1 w → held x h.1 v)
          valid kept _ (valid.reached (behaves_reached beh i)) edge
        intro c ρ u sat pass yes
        have excl := List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 h m
        exact exclusive_sound sat excl x ⟨g,mg,yes⟩
      exact back busy on
    · intro v reach member off
      obtain ⟨⟨y,i⟩, m, rfl⟩ := List.mem_map.mp occurs
      have pass := List.all_eq_true.mp witnesses (y,i) m
      dsimp only at pass
      split at pass <;> try contradiction
      rename_i t ht
      exact opens_sound valid (valid.reached reach) mk (List.mem_of_getElem? ht) pass member
        fun h mh => off _ (List.mem_map_of_mem mh)

end F0.V11.QInd

namespace F0.V11.QInd
open Sym Progress

theorem Plan.holds {a : Plan} {b : Box} {t : TemporalContext} {j : JudgedTwo}
    (ok : a.check b t.base t.fairness j = true) : (TwoContext.mk t [j]).Holds j := by
  obtain ⟨left, legal⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre, kept⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨setup, _⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨static, _⟩ := Bool.and_eq_true_iff.mp setup
  obtain ⟨head, cover⟩ := Bool.and_eq_true_iff.mp static
  have valid := ready_sound head kept legal
  apply from_parts head valid.closed
  intro σ beh fair answers part m
  obtain ⟨r,mr,pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover part m)
  have recurs := drained ok beh fair mr
  have empty : ∀ i, values r.1 (σ i) = [] →
      (match part with
       | .always (.eventually (.atom z)) => TrueAt j z (σ i)
       | .leadsTo (.atom x) (.atom y) => TrueAt j x (σ i) → TrueAt j y (σ i)
       | _ => False) := by
    intro i zero
    obtain ⟨ρ,sat,eq⟩ := valid.reached (behaves_reached beh i)
    rw [← eq] at zero ⊢
    obtain ⟨c,sc,h⟩ := verified sat pass
    cases ev : contents c r.1 b.shape <;> rw [ev] at h <;> try cases h
    rw [contents_sound sc ev] at zero
    subst_vars
    rw [Sx.bind] at h
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false] at h
    split at h <;> try contradiction
    case h_3 => cases h
    · exact atom_sound sc h
    · intro x
      apply Classical.byContradiction
      intro y
      cases pending sc x y h
  split at empty <;> try contradiction
  · intro n _
    obtain ⟨i, le, zero⟩ := recurs n
    exact ⟨i, le, empty i zero _⟩
  · rename_i x y m _
    intro n _ start
    have mx := mem_atom (x := x) (y := y) m
    obtain ⟨_, value⟩ := answers _ (behaves_reached beh n) x mx
    have same := (value (σ (n+1))).symm.trans start
    cases same
    apply Classical.byContradiction
    intro never
    have no : ∀ i, n ≤ i → ¬ TrueAt j y (σ i) := fun i le yes => never ⟨i, le, yes _⟩
    have still : ∀ d, TrueAt j x (σ (n+d)) := by
      intro d
      induction d with
      | zero => exact value
      | succ d ih =>
        rcases beh.2 (n+d) with same | step
        · rw [Nat.add_succ, same]; exact ih
        exact (preserve_sound (r := ⟨x,y⟩) valid m (completed (List.all_eq_true.mp kept))
          (valid.reached (behaves_reached beh _)) ih (no _ (by omega)) _ step).resolve_right (no _ (by omega))
    obtain ⟨i, le, zero⟩ := recurs n
    have pending_ := still (i-n)
    rw [show n+(i-n) = i by omega] at pending_
    exact no i le (empty i zero pending_)
  · obtain ⟨i, _, zero⟩ := recurs 0
    exact False.elim (empty i zero)

end F0.V11.QInd
