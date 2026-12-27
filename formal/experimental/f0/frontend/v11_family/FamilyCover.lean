import FamilyIdle

/-!
# Retain an owner of each resource to preserve idleness

A guard under a choice over workers can need a different witness for each
worker. When the witnesses are owners of fixed values in the same table,
one owner of each value suffices for every guard. Only the proof of
idleness uses the strengthened relation, never the enumeration of states.
-/

namespace F0.V11.Family
variable [Elems]

/-- Cover just one column of the state. Try each eligible column in turn. -/
private def markField : List Sh → Nat → Option (List Sh × Nat)
  | .table (.set s) :: ss, 0 =>
    if s.whole && s.flat then some (.covered (.set s) :: ss, (values 1 s).length) else none
  | s :: ss, i + 1 => (markField ss i).map fun (ts, cost) => (s :: ts, cost)
  | _, _ => none

def idleBound (fs : List Core) (ts : List Act) (S : Sh) (a : Act) : Option Nat :=
  match IdleCheck.best fs ts S 1000 a with
  | some w => some (w.getD 0)
  | none => match S with
    | .data [ss] => (List.range ss.length).findSome? fun i =>
      (markField ss i).bind fun (us, cost) =>
        (widB fs ts 1000 [.data [us]] a).map fun w => cost + w.getD 0
    | _ => none

variable {N : Nat}

/-- A witness list need not be sorted or free of duplicates. The final
view only has to include each witness. -/
private def Keep (N cost : Nat) (Q : List Nat → Prop) : Prop :=
  ∃ W : List Nat, W.length ≤ cost ∧ (∀ i ∈ W, i < N) ∧
    ∀ is, Win N is → (∀ i ∈ W, i ∈ is) → Q is

omit [Elems] in
private theorem owners (p : Nat → V → Prop) (xs : List V) :
    Keep N xs.length fun is => ∀ x ∈ xs, (∃ i, i < N ∧ p i x) → ∃ j ∈ is, p j x := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨W, len, small, law⟩ := ih
    by_cases h : ∃ i, i < N ∧ p i x
    · obtain ⟨i, hi, m⟩ := h
      refine ⟨i :: W, by simpa using len, by simp [hi]; exact small, fun is win kept y hy own => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨i, kept i List.mem_cons_self, m⟩
      exact law is win (fun j hj => kept j (List.mem_cons_of_mem _ hj)) y hy own
    · refine ⟨W, by simp; omega, small, fun is win kept y hy own => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (h own).elim
      exact law is win kept y hy own

private theorem cover_table {s : Sh} {v w} (whole : s.whole = true) (flat : s.flat = true)
    (r : Rel N (List.range N) (.table (.set s)) v w) :
    Keep N (values 1 s).length fun is => Covers N is v := by
  obtain ⟨f, _, rfl, _, rel⟩ := r
  obtain ⟨W, len, small, law⟩ := owners (N := N) (fun i x => ∃ xs, f i = .list xs ∧ x ∈ xs) (values 1 s)
  refine ⟨W, len, small, fun is win kept g eq i hi xs e x m => ?_⟩
  have same := tab_inj (V.list.inj eq)
  rw [← same i hi] at e
  obtain ⟨ys, _, ey, _, good, _⟩ := rel i i (List.getElem?_range hi)
  cases e.symm.trans ey
  have member : x ∈ values 1 s := by
    simpa using rel_values flat (still_rel (Win.all 1) (s := s) (member_still whole (good.2 x m)))
  obtain ⟨j, hj, ys, h, mem⟩ := law is win kept x member ⟨i, hi, xs, e, m⟩
  exact ⟨j, hj, ys, by rw [← same j (win.small j hj), h], mem⟩

private theorem marked : ∀ {ss i us cost vs ws}, markField ss i = some (us, cost) →
    RelAll N (List.range N) ss vs ws →
    Keep N cost fun is => ∀ vs', RelAll N is ss vs vs' → RelAll N is us vs vs'
  | ss, i, _, _, vs, ws, h, r => by
    unfold markField at h
    split at h
    · split at h <;> cases h
      rename_i ok
      obtain ⟨whole, flat⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨v, w, vs, ws, rfl, rfl, rel, _⟩ := r
      obtain ⟨W, len, small, law⟩ := cover_table whole flat rel
      refine ⟨W, len, small, fun is win kept vs' r => ?_⟩
      obtain ⟨_, w, _, ws, e, rfl, rel, tail⟩ := r
      cases e
      exact ⟨_, _, _, _, rfl, rfl, ⟨law is win kept, rel⟩, tail⟩
    · obtain ⟨⟨us, c⟩, e, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      obtain ⟨v, w, vs, ws, rfl, rfl, _, tail⟩ := r
      obtain ⟨W, len, small, law⟩ := marked e tail
      refine ⟨W, len, small, fun is win kept vs' r => ?_⟩
      obtain ⟨_, w, _, ws, e, rfl, rel, tail⟩ := r
      cases e
      exact ⟨_, _, _, _, rfl, rfl, rel, law is win kept ws tail⟩
    · cases h

private theorem mark_record {ss us i cost v} (h : markField ss i = some (us, cost))
    (r : Fits N (.data [ss]) v) :
    Keep N cost fun is => ∀ vs, RelAll N is [.data [ss]] [v] vs → RelAll N is [.data [us]] [v] vs := by
  obtain ⟨t, vs, ws, rfl, _, r⟩ := r
  obtain ⟨W, len, small, law⟩ := marked h (relAt_one r)
  refine ⟨W, len, small, fun is win kept vs' r => ?_⟩
  obtain ⟨_, _, _, _, e, rfl, ⟨t', _, _, rfl, rfl, rel⟩, rfl, rfl⟩ := r
  cases e
  cases t with
  | zero => exact ⟨_, _, _, _, rfl, rfl, ⟨_, _, _, rfl, rfl, law is win kept _ rel⟩, rfl, rfl⟩
  | succ t => exact False.elim rel

theorem idleBound_seen {P : Nat → Prog} {fs ts S a d k v} (T : Text P fs)
    (TA : ∀ N, (P N).acts = fillAs N ts) (r : Fits N S v) (h : idleBound fs ts S a = some d)
    (le : 1000 ≤ k) : Rests P N [S] k [v] a (some d) := by
  intro idle
  unfold idleBound at h
  split at h
  · rename_i w e
    cases h
    obtain ⟨m, W, rfl, len, law⟩ := IdleCheck.best_seen (v := v) T TA e k le idle
    exact ⟨m, W, rfl, len, law⟩
  · split at h <;> try cases h
    obtain ⟨i, _, eq⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨⟨us, cost⟩, hm, eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨w, e, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨W, len, small, law⟩ := mark_record hm r
    obtain ⟨m, W', rfl, len', law'⟩ := widB_seen T TA e k le [v] idle
    refine ⟨cost + m, W ++ W', rfl, ⟨by rw [List.length_append]; exact Nat.add_le_add len len'.1,
      fun i hi => (List.mem_append.mp hi).elim (small i) (len'.2 i)⟩, fun is win kept vs R => ?_⟩
    exact law' is win (fun i hi => kept i (List.mem_append_right _ hi)) vs
      (law is win (fun i hi => kept i (List.mem_append_left _ hi)) vs R)

end F0.V11.Family
