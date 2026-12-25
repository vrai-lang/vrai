import BoundIndex
namespace Frontend.BoundFinite
open F0.Canonical SourceSem

def piece (g : Surface.Graph) (m : String) (vs : List Val) (slots : List (List Nat))
    (i n : Nat) : Bool :=
  match read g m with
  | .error _ => false
  | .ok c => aligned (fun v ids => covers vs (c.edges v) ids && decide (c.diagnostic v = .ok none))
      ((vs.drop i).take n) ((slots.tail.drop i).take n)

private theorem append {α β} {p : α → β → Bool} {as bs cs ds}
    (a : aligned p as bs = true) (b : aligned p cs ds = true) :
    aligned p (as ++ cs) (bs ++ ds) = true := by
  induction as generalizing bs with
  | nil => cases bs with
    | nil => exact b
    | cons => contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons y ys =>
      simp only [aligned, Bool.and_eq_true, List.cons_append] at a ⊢
      exact ⟨a.1, ih a.2⟩

theorem combine {g m vs slots i n k}
    (a : piece g m vs slots i n = true)
    (b : piece g m vs slots (i+n) k = true) :
    piece g m vs slots i (n+k) = true := by
  unfold piece at *
  cases h : read g m <;> simp only [h] at a b ⊢
  · contradiction
  rw [List.take_add,List.take_add (l := slots.tail.drop i),List.drop_drop,List.drop_drop]
  exact append a b

def base (g : Surface.Graph) (m : String) (scope : Coverage) (w : Finite.Witness)
    (slots : List (List Nat)) (n : Nat) :=
  check g m scope fun c =>
    w.policy == policy && w.omitted == Expanded.omitted c.plan && w.failure.isNone &&
    decide (w.states.length = n) && decide (slots.tail.length = n) &&
    covers w.states c.starts (slots.headD [])

theorem finish {g m scope w slots n}
    (h : base g m scope w slots n = true)
    (a : piece g m w.states slots 0 n = true)
    (ne : slots ≠ []) :
    verify g m scope w = true := by
  obtain ⟨c,b,h⟩ := checked h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  apply checkedFast (slots := slots)
  unfold piece at a
  rw [b.1] at a
  simp only [List.drop_zero,List.take_of_length_le (Nat.le_of_eq h.1.1.2),
    List.take_of_length_le (Nat.le_of_eq h.1.2)] at a
  simp only [fast,check,b.1,b.2,decide_true,Bool.true_and,Bool.and_eq_true]
  refine ⟨h.1.1.1,?_⟩
  cases slots with
  | nil => contradiction
  | cons => exact Bool.and_eq_true_iff.mpr ⟨h.2,a⟩
end Frontend.BoundFinite
