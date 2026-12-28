import FamilySeen

/-!
# Members of a flat set

A smaller view has no new members. A chosen full member survives
when the view keeps each of its worker fields. Count fields in a row
by addition and take the maximum across constructors.
-/

namespace F0.V11.Family
set_option linter.unusedSectionVars false
variable [Elems]

mutual
def Sh.slots : Sh → Nat
  | .atom => 1
  | .data rows => Sh.rowSlots rows
  | _ => 0
def Sh.rowSlots : List (List Sh) → Nat
  | [] => 0
  | r :: rs => max (Sh.fieldSlots r) (Sh.rowSlots rs)
def Sh.fieldSlots : List Sh → Nat
  | [] => 0
  | s :: ss => s.slots + Sh.fieldSlots ss
end

namespace Flat
variable {N : Nat} {is : List Nat}

mutual
theorem original (W : Win N is) :
    ∀ {s y}, Sh.flat s = true → Fits is.length s y → ∃ x, Rel N is s x y
  | .bool, y, _, h | .range .., y, _, h => ⟨y, h⟩
  | .atom, y, _, h => by
    obtain ⟨j, i, e, _, rfl⟩ := h
    have lt : j < is.length := by simpa using (List.getElem?_eq_some_iff.mp e).1
    exact ⟨atomV is[j], j, _, List.getElem?_eq_getElem lt, rfl, rfl⟩
  | .data rs, _, f, h => by
    obtain ⟨t, vs, ws, rfl, e, r⟩ := h
    cases e
    obtain ⟨us, r⟩ := originalAt W (rs := rs) f r
    exact ⟨.con t us, t, us, vs, rfl, rfl, r⟩
  | .set _, _, f, _ | .ordered .., _, f, _ | .keyed .., _, f, _
  | .table _, _, f, _ | .covered _, _, f, _ => by cases f
theorem originalAt (W : Win N is) : ∀ {rs t vs}, Sh.flatRows rs = true →
    RelAt is.length (List.range is.length) rs t vs vs → ∃ us, RelAt N is rs t us vs
  | [], _, _, _, h => h.elim
  | _ :: _, 0, _, f, h => originalAll W (Bool.and_eq_true_iff.mp f).1 h
  | _ :: rs, t+1, _, f, h => originalAt W (rs := rs) (t := t) (Bool.and_eq_true_iff.mp f).2 h
theorem originalAll (W : Win N is) : ∀ {ss vs}, Sh.flatAll ss = true →
    RelAll is.length (List.range is.length) ss vs vs → ∃ us, RelAll N is ss us vs
  | [], vs, _, h => ⟨vs, h⟩
  | s :: ss, _, f, h => by
    obtain ⟨x, y, xs, ys, rfl, e, h, t⟩ := h
    cases e
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp f
    obtain ⟨u, hu⟩ := original W (s := s) a h
    obtain ⟨us, hus⟩ := originalAll W (ss := ss) b t
    exact ⟨_, u, x, us, xs, rfl, rfl, hu, hus⟩
end

mutual
theorem retain {Γ env} : ∀ {s x}, Sh.flat s = true → Fits N s x →
    Seen N Γ env (some s.slots) fun is _ => ∃ y, Rel N is s x y
  | .bool, x, _, h | .range .., x, _, h => .always fun _ _ _ _ => ⟨x, h⟩
  | .atom, x, _, h => by
    obtain ⟨j, i, e, rfl, _⟩ := h
    have hi := List.mem_range.mp (List.mem_of_getElem? e)
    refine ⟨1, [i], rfl, ⟨by simp, by simpa⟩, fun is W sub _ _ => ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (sub i (by simp))
    exact ⟨atomV k, k, i, hk, rfl, rfl⟩
  | .data rs, _, f, h => by
    obtain ⟨t, vs, ws, rfl, e, r⟩ := h
    cases e
    refine (retainAt (Γ := Γ) (env := env) (rs := rs) (t := t) f r).mono (.refl _) ?_
    rintro _ _ _ _ ⟨ys, hy⟩
    exact ⟨.con t ys, t, vs, ys, rfl, rfl, hy⟩
  | .set _, _, f, _ | .ordered .., _, f, _ | .keyed .., _, f, _
  | .table _, _, f, _ | .covered _, _, f, _ => by cases f
theorem retainAt {Γ env} : ∀ {rs t vs}, Sh.flatRows rs = true → RelAt N (List.range N) rs t vs vs →
    Seen N Γ env (some (Sh.rowSlots rs)) fun is _ => ∃ ws, RelAt N is rs t vs ws
  | [], _, _, _, h => h.elim
  | r :: _, 0, vs, f, h =>
    (retainAll (Γ := Γ) (env := env) (ss := r) (vs := vs) (Bool.and_eq_true_iff.mp f).1 h).mono
      (.nat (Nat.le_max_left _ _)) fun _ _ _ _ ok => ok
  | _ :: rs, t+1, vs, f, h =>
    (retainAt (Γ := Γ) (env := env) (rs := rs) (t := t) (vs := vs) (Bool.and_eq_true_iff.mp f).2 h).mono
      (.nat (Nat.le_max_right _ _)) fun _ _ _ _ ok => ok
theorem retainAll {Γ env} : ∀ {ss vs}, Sh.flatAll ss = true → RelAll N (List.range N) ss vs vs →
    Seen N Γ env (some (Sh.fieldSlots ss)) fun is _ => ∃ ws, RelAll N is ss vs ws
  | [], vs, _, h => .always fun _ _ _ _ => ⟨vs, h⟩
  | s :: ss, _, f, h => by
    obtain ⟨x, y, xs, ys, rfl, e, h, t⟩ := h
    cases e
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp f
    refine (retain (s := s) a h).both (retainAll (ss := ss) b t) ?_
    rintro _ _ _ _ ⟨y, hy⟩ ⟨ys, hys⟩
    exact ⟨_, x, y, xs, ys, rfl, rfl, hy, hys⟩
end

end Flat
end F0.V11.Family
