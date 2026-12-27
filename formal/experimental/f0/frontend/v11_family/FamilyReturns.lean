import FamilyWindow

/-!
# Rebuilding the worker map in a returned state

When every row succeeds, a view needs only the rows it keeps. When
evaluation stops, it must also keep the first worker whose row failed.
Earlier rows still succeed, in order. This extra worker is charged only
for faults and gaps. Returning several fields still needs at most one,
since evaluation stops at the first failure.
-/

namespace F0.V11.Family
open SourceSem (Res)

set_option linter.unusedSectionVars false
variable [Elems]

/-- An ordinary expression, a fieldwise constructor, or a worker table
that emits one pair per worker using a checked local expression. -/
def retChk (fs : List Core) : Nat → List Sh → Core → Sh → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, S => chk fs (n + 1) Γ e S || match e, S with
    | .con t es, .data rows => match nth rows t with
      | some row => chks (retChk fs n Γ) es row
      | none => false
    | .op .toMap [.collect everyAtom (.list [.con 0 [.var 0, body]])], .table s =>
      match n with
      | k + 4 => chk fs (k + 1) (.atom :: Γ) body s
      | _ => false
    | _, _ => false

def failureCost {α} : Res α → Nat
  | .ok _ => 0
  | _ => 1

private def atRow (f : V → Res V) (i : Nat) : V :=
  match f (atomV i) with
  | .ok v => v
  | _ => default

private def good (f : V → Res V) (i : Nat) : Prop :=
  f (atomV i) = .ok (atRow f i)

private def rowsAt (f : V → Res V) (a n : Nat) :=
  gather (rowResult f) ((List.range' a n).map atomV)

private theorem rows_ok {f} : ∀ {n a}, (∀ i, a ≤ i → i < a + n → good f i) →
    rowsAt f a n = .ok (tabFrom a n (atRow f))
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have rest := rows_ok (f := f) (a := a + 1) (n := n) fun i _ _ => h i (by omega) (by omega)
    unfold rowsAt at rest ⊢
    rw [List.range'_succ, List.map_cons, gather_row (show f (atomV a) = _ from h a (Nat.le_refl _) (by omega)), rest]
    simp only [tabFrom, List.range'_succ, List.map_cons]
    rfl

private theorem first_bad {f} : ∀ {n : Nat}, (¬ ∀ i, i < n → good f i) →
    ∃ i, i < n ∧ ¬ good f i ∧ ∀ j, j < i → good f j
  | 0, h => absurd (fun i hi => (Nat.not_lt_zero i hi).elim) h
  | n + 1, h => by
    by_cases before : ∀ i, i < n → good f i
    · refine ⟨n, by omega, fun ok => h fun i hi => ?_, before⟩
      by_cases eq : i = n
      · exact eq.symm ▸ ok
      · exact before i (by omega)
    · obtain ⟨i, hi, bad, early⟩ := first_bad before
      exact ⟨i, by omega, bad, early⟩

private theorem rows_bad {f i} (bad : ¬ good f i) (before : ∀ j, j < i → good f j) :
    ∀ {n a}, a ≤ i → i < a + n → rowsAt f a n = (f (atomV i)).bind (fun _ => .ok [])
  | 0, _, _, _ => by omega
  | n + 1, a, lo, hi => by
    unfold rowsAt
    rw [List.range'_succ, List.map_cons]
    by_cases eq : a = i
    · subst a
      cases h : f (atomV i) with
      | ok => exact absurd (by simp [good, atRow, h]) bad
      | _ => simp only [gather, rowResult, h, Res.bind]
    · have rest := rows_bad bad before (n := n) (a := a + 1) (by omega) (by omega)
      unfold rowsAt at rest
      rw [gather_row (show f (atomV a) = _ from before a (by omega)), rest]
      cases h : f (atomV i) <;> first | rfl | exact absurd (by simp [good, atRow, h]) bad

private def tableResult (f : V → Res V) (m : Nat) := (rowsAt f 0 m).bind finishTable

private theorem table_ok {f m} (h : ∀ i, i < m → good f i) :
    tableResult f m = .ok (.list (tab m (atRow f))) := by
  unfold tableResult
  rw [rows_ok (f := f) (a := 0) (n := m) (fun i _ hi => h i (by omega)), tab_from]
  simp only [finishTable, buildMap_tab, Res.bind]

private theorem table_bad {f m i} (hi : i < m) (bad : ¬ good f i) (before : ∀ j, j < i → good f j) :
    tableResult f m = f (atomV i) := by
  unfold tableResult
  rw [rows_bad bad before (Nat.zero_le _) (by omega)]
  cases h : f (atomV i) <;> first | rfl | exact absurd (by simp [good, atRow, h]) bad

section
variable {N : Nat} {Γ : List Sh} {env : List V} {P : Nat → Prog} {fs : List Core}

private theorem table_seen {n body s}
    (local_ : ∀ {is}, Win N is → Agree N is (P N) (P is.length) (.atom :: Γ) (n + 1) body s)
    {k} (le : n ≤ k) (env) :
    let f := fun M e x => eval (P M) (k + 1) (x :: e) (fill M body)
    Seen N Γ env (some (failureCost (tableResult (f N env) N))) fun is env' =>
      SameR (Rel N is (.table s)) (tableResult (f N env) N) (tableResult (f is.length env') is.length) := by
  intro f
  have pair : ∀ {is : List Nat} {env'} {j i : Nat}, Win N is → RelAll N is Γ env env' → is[j]? = some i →
      SameR (Rel N is s) (f N env (atomV i)) (f is.length env' (atomV j)) :=
    fun W r e => local_ W _ (by omega) _ _ ⟨_, _, _, _, rfl, rfl, ⟨_, _, e, rfl, rfl⟩, r⟩
  have keep : ∀ {is : List Nat} {env'} {j i : Nat}, Win N is → RelAll N is Γ env env' → is[j]? = some i →
      good (f N env) i → good (f is.length env') j ∧
        Rel N is s (atRow (f N env) i) (atRow (f is.length env') j) := by
    intro is env' j i W r e ok
    have same := pair W r e
    unfold good at ok
    rw [ok] at same
    cases eq : f is.length env' (atomV j) <;> rw [eq] at same <;> try exact same.elim
    exact ⟨by simp [good, atRow, eq], by simp only [atRow, eq]; exact same⟩
  by_cases all : ∀ i, i < N → good (f N env) i
  · rw [table_ok all]
    refine Seen.always (k := 0) fun is env' W r => ?_
    rw [table_ok (f := f is.length env') (m := is.length) (fun j hj =>
      (keep W r (List.getElem?_eq_getElem hj) (all _ (W.small _ (List.getElem_mem hj)))).1)]
    exact ⟨_, _, rfl, rfl, fun j i e => (keep W r e (all i (W.small i (List.mem_of_getElem? e)))).2⟩
  · obtain ⟨i, hi, bad, before⟩ := first_bad all
    rw [table_bad hi bad before]
    have cost : failureCost (f N env (atomV i)) = 1 := by
      cases h : f N env (atomV i) <;> first | rfl | exact absurd (by simp [good, atRow, h]) bad
    rw [cost]
    refine ⟨1, [i], rfl, ⟨by simp, by simpa using hi⟩, fun is W sub env' r => ?_⟩
    obtain ⟨j, e⟩ := List.mem_iff_getElem?.mp (sub i (by simp))
    obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp e
    have prior : ∀ l, l < j → good (f is.length env') l := by
      intro l lt
      have hlt := List.pairwise_iff_getElem.mp W.rising l j (by omega) hj lt
      rw [eq] at hlt
      exact (keep W r (List.getElem?_eq_getElem (by omega : l < is.length)) (before _ hlt)).1
    have same := pair W r e
    have stop : ¬ good (f is.length env') j := by
      intro ok
      unfold good at ok
      rw [ok] at same
      cases h : f N env (atomV i) <;> rw [h] at same <;>
        first | exact same.elim | exact absurd (by simp [good, atRow, h]) bad
    rw [table_bad hj stop prior]
    cases h : f N env (atomV i) <;> rw [h] at same
    · exact absurd (by simp [good, atRow, h]) bad
    · cases u : f is.length env' (atomV j) <;> rw [u] at same <;> exact same
    · cases u : f is.length env' (atomV j) <;> rw [u] at same <;> exact same

private theorem fields_seen {c : Core → Sh → Bool} {f : Nat → List V → Core → Res V}
    (each : ∀ {e s}, c e s = true →
      Seen N Γ env (some (failureCost (f N env e))) fun is env' =>
        SameR (Rel N is s) (f N env e) (f is.length env' e)) :
    ∀ {es ss}, chks c es ss = true →
      Seen N Γ env (some (failureCost (evals (f N env) es))) fun is env' =>
        SameR (RelAll N is ss) (evals (f N env) es) (evals (f is.length env') es)
  | [], [], _ => Seen.always (k := 0) fun _ _ _ _ => ⟨rfl, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | e :: es, s :: ss, h => by
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    have first := each head
    simp only [evals_cons]
    cases eq : f N env e <;> rw [eq] at first
    · rename_i x
      have rest := fields_seen each tail
      have cost : failureCost ((evals (f N env) es).bind fun vs => .ok (x :: vs)) =
          0 + failureCost (evals (f N env) es) := by cases evals (f N env) es <;> rfl
      change Seen N Γ env (some (failureCost ((evals (f N env) es).bind fun vs => .ok (x :: vs)))) _
      rw [cost]
      refine first.both rest fun is env' _ _ a b => ?_
      cases q : f is.length env' e <;> rw [q] at a <;> try exact a.elim
      exact b.bind fun _ _ r => ⟨_, _, _, _, rfl, rfl, a, r⟩
    · refine first.mono (.refl _) fun is env' _ _ a => ?_
      cases q : f is.length env' e <;> rw [q] at a <;> first | exact a.elim | trivial
    · refine first.mono (.refl _) fun is env' _ _ a => ?_
      cases q : f is.length env' e <;> rw [q] at a <;> first | exact a.elim | trivial

theorem ret_seen (T : Text P fs) : ∀ {n Γ e s}, retChk fs n Γ e s = true →
    ∀ k, n ≤ k → ∀ env, Seen N Γ env (some (failureCost (eval (P N) k env (fill N e)))) fun is env' =>
      SameR (Rel N is s) (eval (P N) k env (fill N e)) (eval (P is.length) k env' (fill is.length e))
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, e, s, h => by
    intro k le env
    unfold retChk at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Seen.always fun is env' W r => chk_rel W (T.funcs N) (T.funcs _) h k le env env' r
    split at h
    · rename_i t es rows _
      split at h <;> try cases h
      rename_i row at_
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      let f := fun M env e => eval (P M) k env (fill M e)
      have fields := fields_seen (N := N) (Γ := Γ) (env := env) (f := f)
        (fun ok => ret_seen T ok k (by omega) env) h
      have cost : ∀ r : Res (List V), failureCost (r.bind fun vs => .ok (V.con t vs)) = failureCost r :=
        fun r => by cases r <;> rfl
      simp only [fill, evalAt, evalStep, evals_fills, cost]
      refine fields.mono (.refl _) fun is env' _ _ x => ?_
      exact x.bind fun vs ws r => ⟨t, vs, ws, rfl, rfl, relAt_nth at_ r⟩
    · split at h <;> try cases h
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
      simp only [fill, fills, eval_table]
      simp only [atoms_range]
      exact table_seen (P := P) (N := N) (fun W => chk_rel W (T.funcs _) (T.funcs _) h) (k := k) (by omega) env
    · cases h

end
end F0.V11.Family
