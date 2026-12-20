/-!
# First refusals over a source catalog

A catalog lists source occurrences in source order and a local test for each one. A test
either admits its occurrence or returns one refusal, and every refusal has a catalog rank.
Nothing here knows what an occurrence is. The fragment's grammar instantiates it in
`ScopeClassify`.

`FirstRefusal` is stated directly: the refusal is witnessed by an occurrence, no
occurrence anywhere fails a test of a lower rank, and no earlier occurrence fails a test
of the same rank. `first` computes it. The classification theorem proves that admission
and refusal are disjoint and that exactly one first refusal exists when the input is not
admitted.
-/

namespace Scope

structure Catalog (α ρ : Type) where
  occs : List α
  test : α → Option ρ
  rank : ρ → Nat
  ranks : Nat
  bounded : ∀ r, rank r < ranks

variable {α ρ : Type} (c : Catalog α ρ)

/-- Every occurrence passes its test. -/
def Admitted : Prop := ∀ o ∈ c.occs, c.test o = none

/-- The refusal is produced by the test of an occurrence of this input. -/
def Witnessed (r : ρ) : Prop := ∃ o ∈ c.occs, c.test o = some r

/-- Witnessed at a split of the occurrence list, with every earlier test passing:
every test of a lower rank on every occurrence, and every test of the same rank on the
occurrences before it. -/
def FirstRefusal (r : ρ) : Prop :=
  ∃ pre o post, c.occs = pre ++ o :: post ∧ c.test o = some r ∧
    (∀ o' ∈ c.occs, ∀ r', c.test o' = some r' → c.rank r ≤ c.rank r') ∧
    (∀ o' ∈ pre, ∀ r', c.test o' = some r' → c.rank r < c.rank r')

def atRank (k : Nat) (o : α) : Option ρ :=
  match c.test o with
  | some r => if c.rank r = k then some r else none
  | none => none

def scanFrom : Nat → Nat → Option ρ
  | _, 0 => none
  | k, n + 1 =>
    match c.occs.findSome? (atRank c k) with
    | some r => some r
    | none => scanFrom (k + 1) n

/-- The executable classifier: the first rank with a failing occurrence, then the first
failing occurrence of that rank in source order. -/
def first : Option ρ := scanFrom c 0 c.ranks

theorem atRank_some {k o r} (h : atRank c k o = some r) : c.test o = some r ∧ c.rank r = k := by
  unfold atRank at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, by assumption⟩
    · cases h
  · cases h

theorem atRank_none {k o r} (h : atRank c k o = none) (t : c.test o = some r) : c.rank r ≠ k := by
  intro e
  simp [atRank, t, e] at h

theorem scan_sound {k n r} (low : ∀ o ∈ c.occs, ∀ r', c.test o = some r' → k ≤ c.rank r')
    (h : scanFrom c k n = some r) : FirstRefusal c r := by
  induction n generalizing k with
  | zero => cases h
  | succ n ih =>
    unfold scanFrom at h
    split at h
    · rename_i r₀ hit
      cases h
      obtain ⟨pre, o, post, eq, ho, before⟩ := List.findSome?_eq_some_iff.mp hit
      obtain ⟨t, rk⟩ := atRank_some c ho
      refine ⟨pre, o, post, eq, t, ?_, ?_⟩
      · intro o' m r' t'
        rw [rk]
        exact low o' m r' t'
      · intro o' m r' t'
        have ne := atRank_none c (before o' m) t'
        have le := low o' (by rw [eq]; exact List.mem_append_left _ m) r' t'
        omega
    · rename_i miss
      refine ih ?_ h
      intro o m r' t
      have le := low o m r' t
      have ne : c.rank r' ≠ k := by
        have := (List.findSome?_eq_none_iff.mp miss) o m
        exact atRank_none c this t
      omega

theorem scan_none {k n} (low : ∀ o ∈ c.occs, ∀ r', c.test o = some r' → k ≤ c.rank r')
    (cover : c.ranks ≤ k + n) (h : scanFrom c k n = none) : Admitted c := by
  induction n generalizing k with
  | zero =>
    intro o m
    cases t : c.test o with
    | none => rfl
    | some r =>
      have := low o m r t
      have := c.bounded r
      omega
  | succ n ih =>
    unfold scanFrom at h
    split at h
    · cases h
    · rename_i miss
      refine ih ?_ (by omega) h
      intro o m r' t
      have le := low o m r' t
      have ne := atRank_none c ((List.findSome?_eq_none_iff.mp miss) o m) t
      omega

theorem first_sound {r} (h : first c = some r) : FirstRefusal c r :=
  scan_sound c (fun _ _ _ _ => Nat.zero_le _) h

theorem first_none (h : first c = none) : Admitted c :=
  scan_none c (fun _ _ _ _ => Nat.zero_le _) (by omega) h

theorem FirstRefusal.witnessed {r} (h : FirstRefusal c r) : Witnessed c r := by
  obtain ⟨pre, o, post, eq, t, _⟩ := h
  exact ⟨o, by rw [eq]; simp, t⟩

theorem admitted_iff : Admitted c ↔ ¬ ∃ r, Witnessed c r := by
  constructor
  · rintro h ⟨r, o, m, t⟩
    rw [h o m] at t
    cases t
  · intro h o m
    cases t : c.test o with
    | none => rfl
    | some r => exact absurd ⟨r, o, m, t⟩ h

theorem first_admitted : first c = none ↔ Admitted c := by
  constructor
  · exact first_none c
  · intro h
    cases e : first c with
    | none => rfl
    | some r =>
      have := (admitted_iff c).mp h
      exact absurd ⟨r, (first_sound c e).witnessed⟩ this

/-- Two splits of one list at failing occurrences of the same rank, neither preceded by
a failure of that rank, are the same split. -/
theorem FirstRefusal.unique {r r'} (h : FirstRefusal c r) (h' : FirstRefusal c r') : r = r' := by
  obtain ⟨pre, o, post, eq, t, low, before⟩ := h
  obtain ⟨pre', o', post', eq', t', low', before'⟩ := h'
  have m : o ∈ c.occs := by rw [eq]; simp
  have m' : o' ∈ c.occs := by rw [eq']; simp
  have same : c.rank r = c.rank r' := by
    have := low o' m' r' t'
    have := low' o m r t
    omega
  rcases Nat.lt_trichotomy pre.length pre'.length with lt | len | gt
  · have : o ∈ pre' := by
      have get := congrArg (·[pre.length]?) (eq.symm.trans eq')
      simp [List.getElem?_append_left lt] at get
      exact List.mem_of_getElem? get.symm
    have := before' o this r t
    omega
  · have get := congrArg (·[pre.length]?) (eq.symm.trans eq')
    simp [len] at get
    rw [get] at t
    rw [t] at t'
    exact Option.some.inj t'
  · have : o' ∈ pre := by
      have get := congrArg (·[pre'.length]?) (eq'.symm.trans eq)
      simp [List.getElem?_append_left gt] at get
      exact List.mem_of_getElem? get.symm
    have := before o' this r' t'
    omega

theorem disjoint {r} (a : Admitted c) (h : FirstRefusal c r) : False := by
  obtain ⟨o, m, t⟩ := h.witnessed
  rw [a o m] at t
  cases t

/-- Section 4.2 of the scope: admission is the absence of any witnessed refusal, and an
input that is not admitted has exactly one first refusal. -/
theorem classify : (Admitted c ↔ ¬ ∃ r, Witnessed c r) ∧ (Admitted c ∨ ∃ r, FirstRefusal c r ∧ ∀ r', FirstRefusal c r' → r' = r) := by
  refine ⟨admitted_iff c, ?_⟩
  cases e : first c with
  | none => exact .inl (first_none c e)
  | some r => exact .inr ⟨r, first_sound c e, fun _ h => h.unique c (first_sound c e)⟩

theorem first_iff {r} : first c = some r ↔ FirstRefusal c r := by
  constructor
  · exact first_sound c
  · intro h
    cases e : first c with
    | none => exact (disjoint c (first_none c e) h).elim
    | some r' => rw [(first_sound c e).unique c h]

end Scope
