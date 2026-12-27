import FamilySeen

/-!
# A finite integer interval that depends on the state

The endpoints can vary with the environment, but must agree with their
views. A successful evaluation gives the identical ordered list on both
sides. Its enclosing interval bounds its length and the shape of a binder.
-/

namespace F0.V11.Family
open SourceSem (Res)

set_option linter.unusedSectionVars false
variable [Elems]

/-- A successful domain and its view have the same elements in the same
order, including repetitions. Faults and gaps pass through separately. -/
def SameList (s : Sh) (cap : Nat) (v w : V) : Prop :=
  ∃ xs : List V, v = .list xs ∧ w = .list xs ∧ xs.length ≤ cap ∧ ∀ x ∈ xs, s.still x = true

namespace Interval

def plan (n : Nat) (Γ : List Sh) (inc : Bool) (a b : Core) : Option (Sh × Nat) :=
  match intHint (inf n Γ) a, intHint (inf n Γ) b with
  | some (.range lo u), some (.range l hi) =>
    if chk n Γ a (.range lo u) && chk n Γ b (.range l hi) then
      let last := if inc then hi else hi - 1
      some (.range lo last, (last + 1 - lo).toNat)
    else none
  | _, _ => none

private theorem items {lo hi l u a b} (inc : Bool)
    (left : a ∈ rangeEntries lo u) (right : b ∈ rangeEntries l hi) :
    let last := if inc then hi else hi - 1
    SameR (SameList (.range lo last) (last + 1 - lo).toNat)
      (apply (.range inc) [a, b]) (apply (.range inc) [a, b]) := by
  simp only [rangeEntries, rangeSet, ite_true, List.mem_map, List.mem_range] at left right
  obtain ⟨i, hi', rfl⟩ := left
  obtain ⟨j, hj, rfl⟩ := right
  intro last
  simp only [apply, opInts, rangeSet, SameR, SameList]
  refine ⟨_, rfl, rfl, ?_, ?_⟩
  · simp only [List.length_map, List.length_range, Int.ofNat_eq_natCast]
    unfold last
    split <;> omega
  · intro x hx
    apply mem_iff.mpr
    simp only [List.mem_map, List.mem_range, Int.ofNat_eq_natCast] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [rangeEntries, rangeSet, ite_true, List.mem_map, List.mem_range, Int.ofNat_eq_natCast]
    refine ⟨i + k, ?_, by congr 1; omega⟩
    unfold last
    cases inc <;> simp at hk ⊢ <;> omega

theorem agree {N is n Γ inc a b s cap env env' k} {p q : Prog}
    (h : plan n Γ inc a b = some (s, cap)) (le : n ≤ k)
    (W : Win N is) (R : RelAll N is Γ env env') :
    SameR (SameList s cap) (eval p (k+1) env (fill N (.op (.range inc) [a, b])))
      (eval q (k+1) env' (fill is.length (.op (.range inc) [a, b]))) := by
  unfold plan at h
  split at h <;> try cases h
  split at h <;> try cases h
  rename_i good
  obtain ⟨ca, cb⟩ := Bool.and_eq_true_iff.mp good
  refine two a b _ _ (chk_rel W ca k le env env' R) (chk_rel W cb k le env env' R) ?_
  rintro v _ w _ ⟨rfl, mv⟩ ⟨rfl, mw⟩
  exact items inc mv mw

end Interval

end F0.V11.Family
