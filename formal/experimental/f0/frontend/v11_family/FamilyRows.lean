import FamilyExpr

/-!
# The union of local sets

`{e(i) for i: Worker}.flatten()` evaluates the rows in order, removes
duplicate rows, then flattens them and removes duplicate members. Keep
an owner to retain a member, or the first failing worker to retain an error.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

set_option linter.unusedSectionVars false
variable [Elems]

@[match_pattern] abbrev rowUnion (e : Core) : Core :=
  .op .flatten [.op .toSet [.collect everyAtom (.list [e])]]

private def singleRow (f : V → Res V) (v : V) : Res V :=
  (f v).bind fun w => .ok (.list [w])

def rowSets (N : Nat) (f : V → Res V) : Res V :=
  (gather (singleRow f) (atoms N)).bind fun vs => opFlatten (toSet vs)

theorem eval_rows (p : Prog) (N k : Nat) (env : List V) (e : Core) :
    eval p (k + 4) env (fill N (rowUnion e)) =
      rowSets N (fun v => eval p k (v :: env) (fill N e)) := by
  let f := fun v => eval p k (v :: env) (fill N e)
  have body : (fun v => eval p (k + 1) (v :: env) (.list [fill N e])) = singleRow f := by
    funext v
    change (evals (eval p k (v :: env)) [fill N e]).bind (fun vs => .ok (V.list vs)) = _
    rw [evals_cons]
    unfold singleRow f
    cases eval p k (v :: env) (fill N e) <;> rfl
  have inner : eval p (k + 2) env (.collect (.lit (.list (atoms N))) (.list [fill N e])) =
      (gather (singleRow f) (atoms N)).bind fun vs => .ok (.list vs) := by
    rw [← body]
    rfl
  change (evals (eval p (k + 3) env) [.op .toSet [.collect (.lit (.list (atoms N))) (.list [fill N e])]]).bind
    (apply .flatten) = rowSets N f
  rw [evals_cons]
  change (((evals (eval p (k + 2) env) [.collect (.lit (.list (atoms N))) (.list [fill N e])]).bind
    (apply .toSet)).bind (fun v => (evals (eval p (k + 3) env) []).bind fun vs => .ok (v :: vs))).bind
    (apply .flatten) = _
  rw [evals_cons, inner, rowSets]
  cases gather (singleRow f) (atoms N) <;> rfl

private theorem flat_lists : ∀ {vs : List V}, (∀ v ∈ vs, ∃ xs, v = .list xs) →
    ∃ ys, flat vs = some ys ∧ ∀ x, x ∈ ys ↔ ∃ xs, V.list xs ∈ vs ∧ x ∈ xs
  | [], _ => ⟨[], rfl, by simp⟩
  | v :: vs, h => by
    obtain ⟨xs, rfl⟩ := h v List.mem_cons_self
    obtain ⟨ys, e, mem⟩ := flat_lists (vs := vs) fun y m => h y (List.mem_cons_of_mem _ m)
    refine ⟨xs ++ ys, by rw [flat, e]; rfl, fun x => ?_⟩
    simp only [List.mem_append, mem, List.mem_cons, V.list.injEq, or_and_right, exists_or, exists_eq_left]

private theorem flat_only : ∀ {vs ys}, flat vs = some ys → ∀ v ∈ vs, ∃ xs, v = V.list xs
  | [], _, _, _, m => by cases m
  | v :: vs, _, e, _, m => by
    cases v <;> try cases e
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, rfl⟩
    · obtain ⟨_, he, _⟩ := Option.map_eq_some_iff.mp e
      exact flat_only he _ m

private def Success (r : Res V) : Prop := ∃ v, r = .ok v

private theorem gather_rows (f : V → Res V) : ∀ n a,
    (∃ vs, gather (singleRow f) ((List.range' a n).map atomV) = .ok vs ∧
      (∀ i, a ≤ i → i < a + n → Success (f (atomV i))) ∧
      ∀ v, v ∈ vs ↔ ∃ i, a ≤ i ∧ i < a + n ∧ f (atomV i) = .ok v) ∨
    ∃ i, a ≤ i ∧ i < a + n ∧ (∀ j, a ≤ j → j < i → Success (f (atomV j))) ∧
      ¬Success (f (atomV i)) ∧ ∀ g : List V → Res V,
        (gather (singleRow f) ((List.range' a n).map atomV)).bind g = f (atomV i)
  | 0, a => .inl ⟨[], rfl, fun i h k => by omega, by simp; omega⟩
  | n + 1, a => by
    simp only [List.range'_succ, List.map_cons]
    cases e : f (atomV a) with
    | ok v =>
      have here : singleRow f (atomV a) = .ok (.list [v]) := by rw [singleRow, e]; rfl
      rcases gather_rows f n (a + 1) with ⟨vs, eq, ok, mem⟩ | ⟨i, lo, hi, before, bad, stop⟩
      · refine .inl ⟨v :: vs, by rw [gather, here, eq]; rfl, fun i l u => ?_, fun y => ?_⟩
        · rcases Nat.lt_or_eq_of_le l with h | rfl
          · exact ok i h (by omega)
          · exact ⟨v, e⟩
        · rw [List.mem_cons, mem]
          constructor
          · rintro (rfl | ⟨i, h, k, m⟩)
            · exact ⟨_, Nat.le_refl _, by omega, e⟩
            · exact ⟨i, by omega, by omega, m⟩
          · rintro ⟨i, l, u, m⟩
            rcases Nat.lt_or_eq_of_le l with h | rfl
            · exact .inr ⟨i, h, by omega, m⟩
            · exact .inl (Res.ok.inj (m.symm.trans e))
      · refine .inr ⟨i, by omega, by omega, fun j l u => ?_, bad, fun g => ?_⟩
        · rcases Nat.lt_or_eq_of_le l with h | rfl
          · exact before j h u
          · exact ⟨v, e⟩
        · rw [gather, here, ← stop (fun ys => g (v :: ys))]
          cases gather (singleRow f) ((List.range' (a + 1) n).map atomV) <;> rfl
    | fault | gap =>
      refine .inr ⟨a, Nat.le_refl _, by omega, fun j l u => by omega, by simp [Success, e], fun g => ?_⟩
      rw [gather, singleRow, e]; rfl

/-- The full lookup and the projected lookup agree at every retained index. -/
def RowsRel (N : Nat) (is : List Nat) (s : Sh) (f g : V → Res V) : Prop :=
  ∀ j i, is[j]? = some i → SameR (Rel N is (.set s)) (f (atomV i)) (g (atomV j))

def Owns (f : V → Res V) (i : Nat) (x : V) : Prop :=
  ∃ xs, f (atomV i) = .ok (.list xs) ∧ x ∈ xs

structure AllRows (N : Nat) (f : V → Res V) (xs : List V) : Prop where
  eval : rowSets N f = .ok (.list xs)
  sets : ∀ i, i < N → ∃ vs, f (atomV i) = .ok (.list vs)
  mem : ∀ x, x ∈ xs ↔ ∃ i, i < N ∧ Owns f i x

private theorem success_same {P : V → V → Prop} {r r'} (h : SameR P r r') :
    Success r ↔ Success r' := by
  cases r <;> cases r' <;> first | exact h.elim | simp [Success]

private theorem no_value {P : V → V → Prop} {r r'} (h : SameR P r r') (bad : ¬ Success r) :
    SameR (fun _ _ => False) r r' := by
  cases r <;> cases r' <;> first | exact h.elim | exact (bad ⟨_, rfl⟩).elim | trivial

/-- A non-list result can never have a related row on a view keeping that
worker. A fault or gap requires retaining the first worker that fails. -/
theorem rows_cases {N : Nat} {f : V → Res V} :
    (∃ xs, AllRows N f xs) ∨
    (¬Success (rowSets N f)) ∧ ∃ i, i < N ∧ (¬ ∃ xs, f (atomV i) = .ok (.list xs)) ∧
      ∀ {is s g}, Win N is → i ∈ is → RowsRel N is s f g →
      SameR (fun _ _ => False) (rowSets N f) (rowSets is.length g) := by
  rcases gather_rows f N 0 with ⟨vs, e, ok, mem⟩ | ⟨i, _, hi, before, fail, stop⟩
  · have eq : rowSets N f = opFlatten (toSet vs) := by rw [rowSets, atoms_range, e]; rfl
    by_cases good : ∀ v ∈ toSet vs, ∃ xs, v = .list xs
    · obtain ⟨ys, h, all⟩ := flat_lists good
      refine .inl ⟨toSet ys, by rw [eq, opFlatten, h], fun i hi => ?_, fun x => ?_⟩
      · obtain ⟨v, hv⟩ := ok i (Nat.zero_le _) (by omega)
        obtain ⟨xs, rfl⟩ := good v (mem_toSet.mpr ((mem v).mpr ⟨i, Nat.zero_le _, by omega, hv⟩))
        exact ⟨_, hv⟩
      · rw [mem_toSet, all]
        constructor
        · rintro ⟨xs, h, m⟩
          obtain ⟨i, _, hi, e⟩ := (mem _).mp (mem_toSet.mp h)
          exact ⟨i, by omega, xs, e, m⟩
        · rintro ⟨i, hi, xs, e, m⟩
          exact ⟨xs, mem_toSet.mpr ((mem _).mpr ⟨i, Nat.zero_le _, by omega, e⟩), m⟩
    · have no : flat (toSet vs) = none := by
        cases h : flat (toSet vs) with
        | some => exact (good (flat_only h)).elim
        | none => rfl
      refine .inr ⟨by rw [eq, opFlatten, no]; simp [Success, bad], ?_⟩
      obtain ⟨v, h⟩ := Classical.not_forall.mp good
      obtain ⟨m, wrong⟩ := Classical.not_imp.mp h
      obtain ⟨i, _, hi, e⟩ := (mem _).mp (mem_toSet.mp m)
      refine ⟨i, by omega, ?_, fun {is s g} _ kept R => ?_⟩
      · rintro ⟨xs, hx⟩; exact wrong ⟨xs, Res.ok.inj (e.symm.trans hx)⟩
      obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp kept
      have r := R j i at_
      rw [e] at r
      cases eg : g (atomV j) <;> rw [eg] at r <;> try exact r.elim
      obtain ⟨xs, _, eq, _⟩ := r
      exact (wrong ⟨xs, eq⟩).elim
  · have eq : rowSets N f = f (atomV i) := by rw [rowSets, atoms_range, stop]
    refine .inr ⟨by rw [eq]; exact fail, i, by omega, ?_, fun {is s g} W kept R => ?_⟩
    · rintro ⟨xs, e⟩; exact fail ⟨_, e⟩
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp kept
    obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp at_
    have fail' := mt (success_same (R j i at_)).mpr fail
    rcases gather_rows g is.length 0 with ⟨_, _, all, _⟩ | ⟨j', _, _, before', fail'', stop'⟩
    · exact (fail' (all j (Nat.zero_le _) (by omega))).elim
    have jj : j' = j := by
      rcases Nat.lt_trichotomy j' j with lt | eq | gt
      · have sub := List.getElem?_eq_getElem (l := is) (i := j') (by omega)
        refine (fail'' ((success_same (R _ _ sub)).mp (before _ (Nat.zero_le _) ?_))).elim
        have := List.pairwise_iff_getElem.mp W.rising j' j (by omega) hj lt
        rwa [hj'] at this
      · exact eq
      · exact (fail' (before' j (Nat.zero_le _) gt)).elim
    subst j'
    rw [eq, rowSets, atoms_range, stop']
    exact no_value (R _ _ at_) fail

/-- A fixed value belongs to the projected union exactly when one of its
owners was kept. An empty union therefore stays empty on every view. -/
theorem AllRows.view {N is s f g xs} (all : AllRows N f xs) (W : Win N is)
    (o : Sh.whole s = true) (R : RowsRel N is s f g) :
    ∃ ys, rowSets is.length g = .ok (.list ys) ∧ ∀ x, x ∈ ys ↔ ∃ i ∈ is, Owns f i x := by
  have row : ∀ j i, is[j]? = some i → ∃ vs, g (atomV j) = .ok (.list vs) ∧
      ∀ x, Owns g j x ↔ Owns f i x := by
    intro j i at_
    obtain ⟨us, e⟩ := all.sets i (W.small i (List.mem_of_getElem? at_))
    have h := R j i at_
    rw [e] at h
    cases e' : g (atomV j) <;> rw [e'] at h <;> try exact h.elim
    obtain ⟨us', vs, eq, rfl, a, b, rel⟩ := h
    cases eq
    refine ⟨vs, rfl, fun x => ?_⟩
    simp [Owns, e, e']
    exact (fixed_mem W o a.2 b.2 rel x).symm
  rcases rows_cases (N := is.length) (f := g) with ⟨ys, view⟩ | ⟨_, j, hj, no, _⟩
  · refine ⟨ys, view.eval, fun x => ?_⟩
    rw [view.mem]
    constructor
    · rintro ⟨j, hj, own⟩
      have at_ := List.getElem?_eq_getElem (l := is) (i := j) hj
      obtain ⟨_, _, eq⟩ := row _ _ at_
      exact ⟨_, List.mem_of_getElem? at_, (eq x).mp own⟩
    · rintro ⟨i, m, own⟩
      obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨_, _, eq⟩ := row _ _ at_
      exact ⟨j, (List.getElem?_eq_some_iff.mp at_).1, (eq x).mpr own⟩
  · obtain ⟨_, e, _⟩ := row _ _ (List.getElem?_eq_getElem (l := is) (i := j) hj)
    exact (no ⟨_, e⟩).elim

end F0.V11.Family
