import Std.Data.HashMap.Lemmas

/- A key selects a short list. It need not distinguish any two values.
   In particular, no correctness assumption about serialization is needed. -/
namespace F0029.Unique
variable {α : Type} (key : α → String)

private abbrev Table (α : Type) := Std.HashMap String (List α)

private def bucket (t : Table α) (x : α) : List α :=
  t[key x]?.getD []

private def add (t : Table α) (x : α) : Table α :=
  t.insert (key x) (x :: bucket key t x)

private theorem added (t : Table α) (x y : α) :
    y ∈ bucket key (add key t x) y ↔ y = x ∨ y ∈ bucket key t y := by
  unfold bucket add
  rw [Std.HashMap.getElem?_insert]
  by_cases eq : key x = key y
  · simp [bucket, eq]
  · have ne : y ≠ x := fun h => eq (congrArg key h.symm)
    simp [eq, ne]

variable [DecidableEq α]

private def scan (t : Table α) : List α → Bool
  | [] => true
  | x :: xs =>
    if x ∈ bucket key t x then false
    else scan (add key t x) xs

private theorem scan_iff (xs : List α) (t : Table α) :
    scan key t xs = true ↔ xs.Nodup ∧ ∀ y ∈ xs, y ∉ bucket key t y := by
  induction xs generalizing t with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan, List.nodup_cons]
    constructor
    · intro h
      split at h
      · cases h
      next fresh =>
        obtain ⟨ok, clear⟩ := (ih _).mp h
        refine ⟨⟨fun hx => clear x hx ((added key t x x).mpr (.inl rfl)), ok⟩, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hm
        · exact fresh
        · exact fun old => clear y hm ((added key t x y).mpr (.inr old))
    · rintro ⟨⟨newHead, ok⟩, clear⟩
      rw [ite_eq_right (clear x (by simp))]
      refine (ih _).mpr ⟨ok, ?_⟩
      intro y hy old
      rcases (added key t x y).mp old with rfl | hm
      · exact newHead hy
      · exact clear y (List.mem_cons_of_mem _ hy) hm

def check (xs : List α) : Bool := scan key ∅ xs

theorem check_eq (xs : List α) : check key xs = decide xs.Nodup := by
  rw [Bool.eq_iff_iff, check, scan_iff, decide_eq_true_eq]
  simp [bucket]

-- Maximal collision, including a duplicate separated from the first value.
#guard check (fun _ => "") [5, 7, 8]
#guard !check (fun _ => "") [5, 7, 8, 5]
#print axioms check_eq

end F0029.Unique
