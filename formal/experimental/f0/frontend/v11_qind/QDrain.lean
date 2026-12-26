import Progress

/-!
A strongly fair step may have to wait for a collection of blockers to clear.
If each blocker clears recurrently and no new one can join a nonempty group,
the whole group clears recurrently. While a nonempty finite list stays fixed,
one of its members supplies such a group. On every change the list gets
shorter. These two facts force the list to become empty.
-/
namespace F0.V11.QInd
open Progress

private theorem from_index {i : Nat} {P : Nat → Prop} (zero : P i)
    (step : ∀ m, i ≤ m → P m → P (m+1)) : ∀ m, i ≤ m → P m := by
  have aux : ∀ d, P (i+d) := by
    intro d
    induction d with
    | zero => exact zero
    | succ d h => exact step (i+d) (by omega) h
  intro m le
  have h := aux (m-i)
  rwa [show i+(m-i) = m by omega] at h

theorem clears {σ : Nat → V} {bs : List (V → Prop)}
    (often : ∀ b ∈ bs, ∀ n, ∃ m, n ≤ m ∧ ¬ b (σ m))
    (closed : ∀ n, (∃ b ∈ bs, b (σ n)) → ∀ b ∈ bs, b (σ (n+1)) → b (σ n))
    (n : Nat) : ∃ m, n ≤ m ∧ ∀ b ∈ bs, ¬ b (σ m) := by
  apply Classical.byContradiction
  intro no
  have never : ∀ m, n ≤ m → ∃ b ∈ bs, b (σ m) := by
    intro m le
    apply Classical.byContradiction
    intro h
    exact no ⟨m, le, fun b mem on => h ⟨b, mem, on⟩⟩
  have stays : ∀ b ∈ bs, ∃ i, ∀ m, i ≤ m → ¬ b (σ m) := by
    intro b mem
    obtain ⟨i, le, off⟩ := often b mem n
    refine ⟨i, ?_⟩
    refine from_index (P := fun m => ¬ b (σ m)) (i := i) off ?_
    exact fun m h ih on => ih (closed m (never m (Nat.le_trans le h)) b mem on)
  have together : ∀ xs : List (V → Prop), (∀ b ∈ xs, b ∈ bs) →
      ∃ i, ∀ m, i ≤ m → ∀ b ∈ xs, ¬ b (σ m) := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨0, by simp⟩
    | cons b xs ih =>
      intro sub
      obtain ⟨i, hb⟩ := stays b (sub b List.mem_cons_self)
      obtain ⟨j, hx⟩ := ih fun a h => sub a (List.mem_cons_of_mem _ h)
      refine ⟨max i j, ?_⟩
      intro m le a h
      rcases List.mem_cons.mp h with rfl | ha
      · exact hb m (by omega)
      · exact hx m (by omega) a ha
  obtain ⟨i, off⟩ := together bs fun _ m => m
  exact no ⟨max n i, by omega, off _ (by omega)⟩

theorem drains {p : Program} {f : Fairness} {σ : Nat → V} (beh : p.Behaves σ) (fair : f.Fair σ)
    (xs : V → List V) (k : Clause) (mem : k ∈ f.clauses) (strong : k.strong = true)
    (kept : ∀ v, Reached p v → xs v ≠ [] → ∀ w ∈ p.edges v, xs w = xs v ∨ (xs w).length < (xs v).length)
    (down : ∀ v, Reached p v → xs v ≠ [] → ∀ w, f.Takes k v w → (xs w).length < (xs v).length)
    (window : ∀ x, (∃ v, Reached p v ∧ x ∈ xs v) → ∃ bs : List (V → Prop),
      (∀ b ∈ bs, ∀ n, ∃ m, n ≤ m ∧ ¬ b (σ m)) ∧
      (∀ n, (∃ b ∈ bs, b (σ n)) → ∀ b ∈ bs, b (σ (n+1)) → b (σ n)) ∧
      (∀ v, Reached p v → x ∈ xs v → (∀ b ∈ bs, ¬ b v) → Enabled f k v))
    (n : Nat) : ∃ m, n ≤ m ∧ xs (σ m) = [] := by
  suffices ∀ a i, (xs (σ i)).length < a → ∃ m, i ≤ m ∧ xs (σ m) = [] from
    this _ n (Nat.lt_succ_self _)
  intro a
  induction a with
  | zero => intro i lt; omega
  | succ a ih =>
    intro i lt
    by_cases smaller : ∃ m, i ≤ m ∧ (xs (σ m)).length < (xs (σ i)).length
    · obtain ⟨m, le, low⟩ := smaller
      obtain ⟨l, h, empty⟩ := ih m (by omega)
      exact ⟨l, Nat.le_trans le h, empty⟩
    by_cases empty : xs (σ i) = []
    · exact ⟨i, Nat.le_refl _, empty⟩
    have same : ∀ m, i ≤ m → xs (σ m) = xs (σ i) := by
      refine from_index (P := fun m => xs (σ m) = xs (σ i)) (i := i) rfl ?_
      intro m h eq
      rcases beh.2 m with same | step
      · rw [same, eq]
      rcases kept _ (behaves_reached beh m) (by rwa [eq]) _ step with keep | low
      · exact keep.trans eq
      · exact False.elim (smaller ⟨m+1, by omega, by rwa [eq] at low⟩)
    rcases fair k mem with off | takes
    · rw [strong] at off
      obtain ⟨j, dis⟩ := off
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ empty
      obtain ⟨bs, often, closed, enable⟩ := window x ⟨_, behaves_reached beh i, hx⟩
      obtain ⟨m, le, clear⟩ := clears often closed (max i j)
      have hx' : x ∈ xs (σ m) := by rw [same m (by omega)]; exact hx
      exact False.elim ((enable _ (behaves_reached beh m) hx' clear).not_disabled (dis m (by omega)))
    · obtain ⟨m, le, step⟩ := takes i
      have low := down _ (behaves_reached beh m) (by rwa [same m le]) _ step
      rw [same m le, same (m+1) (by omega)] at low
      omega

end F0.V11.QInd

namespace F0.V11.QInd
open Sym

/-- Positions of fields and entries in the chosen shape. There are no field
names in a plan. A position must recover its value on the actual state. -/
abbrev Path := List Nat

def project : Path → V → V
  | [], v => v
  | i :: is, .con _ vs | i :: is, .list vs => project is (vs[i]?.getD default)
  | _, _ => default

def select (c : Cube) : Path → Sv → Option Sv
  | [], s => some s
  | i :: is, s =>
    (match s.fields c with
      | some (_, vs) => some vs
      | none => s.elems c).bind fun vs => vs[i]?.bind (select c is)

theorem selected {c : Cube} {ρ} (sat : c.Sat ρ) :
    ∀ {path v w}, select c path v = some w → project path (v.inst ρ) = w.inst ρ
  | [], _, _, h => by cases h; rfl
  | i :: is, v, w, h => by
    rw [select] at h
    obtain ⟨vs, hv, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, step⟩ := Option.bind_eq_some_iff.mp tail
    have get : (insts ρ vs)[i]? = some (s.inst ρ) := by rw [insts_map, List.getElem?_map, hs]; rfl
    split at hv
    · rename_i _ _ eq
      cases hv
      rw [fields_sound sat eq, project, get]
      exact selected sat step
    · rw [elems_sound sat hv, project, get]
      exact selected sat step

def items : V → List V
  | .list vs => vs
  | _ => []

def values (path : Path) (v : V) := items (project path v)

def contents (c : Cube) (path : Path) (s : Sv) : Sx (List V) :=
  match select c path s with
  | none => .need .stuck
  | some w => match w.known c with
    | some v => .ok (items v)
    | none => match w with
      | .cell i => .need (.split i)
      | _ => .need .stuck

theorem contents_sound {c : Cube} {ρ path s vs} (sat : c.Sat ρ) (h : contents c path s = .ok vs) :
    values path (s.inst ρ) = vs := by
  unfold contents at h
  split at h <;> try contradiction
  rename_i w sel
  split at h
  · rename_i v eq
    cases h
    rw [values, selected sat sel, known_sound sat eq]
  · cases w <;> cases h

end F0.V11.QInd
