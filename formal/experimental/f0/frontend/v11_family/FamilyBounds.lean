import FamilyShape

/-!
# Fixed integer bounds in cutoff states

The source checks the bounds of every state it visits. Compare the proposed
shape with the actual erased type and definition table, for arbitrary N.
Only a part erased to `never` can skip its check. Table keys must be erased.
-/

namespace F0.V11.Family
open SourceSem (Res)

namespace Bounds

private def fields (f : Ty → Sh → Bool) : List Ty → List Sh → Bool
  | [], [] => true
  | t :: ts, s :: ss => f t s && fields f ts ss
  | _, _ => false

private def inRange (a b : Int) : V → Bool
  | .int z => ile a z && ile z b
  | _ => false

/-- Check the whole proposed interval, including both endpoints.
Recurse into records, tuples, sets and worker or fixed-enumeration tables. -/
def check (ds : Defs) : Nat → Ty → Sh → Bool
  | 0, _, _ => false
  | n + 1, t, s => match t, s with
    | .never, _ => true
    | .range a b, .range lo hi => (rangeEntries lo hi).all (inRange a b)
    | .data d, .data [ss] => match nth ds d with
      | some (ts :: _) => fields (check ds n) ts ss
      | _ => false
    | .tuple ts, .data [ss] => fields (check ds n) ts ss
    | .set t, .set s => check ds n t s
    | .map .never t, .table s | .map .never t, .keyed _ s => check ds n t s
    | _, _ => false

private theorem fields_ok {N} {f : Ty → Sh → Bool} {g : Ty → V → Res Bool}
    (ok : ∀ {t s v w}, f t s = true → Rel N (List.range N) s v w → g t v = .ok true) :
    ∀ {ts ss vs ws}, fields f ts ss = true → RelAll N (List.range N) ss vs ws →
      ts.length = vs.length ∧ allOk (fun p : Ty × V => g p.1 p.2) (ts.zip vs) = .ok true
  | [], [], _, _, _, h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, c, _ | _ :: _, [], _, _, c, _ => by cases c
  | t :: ts, s :: ss, _, _, c, h => by
    obtain ⟨v, w, vs, ws, rfl, rfl, r, rs⟩ := h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp c
    obtain ⟨len, rest⟩ := fields_ok (f := f) (g := g) (N := N) (ts := ts) (ss := ss) @ok b rs
    exact ⟨congrArg Nat.succ len, by simp only [List.zip_cons_cons, allOk, ok a r]; exact rest⟩

private theorem table_ok {ds : Defs} {m k : Nat} {t : Ty} {f : Nat → V}
    (h : ∀ i, i < k → within ds (m + 1) t (f i) = .ok true) :
    within ds (m + 3) (.map .never t) (.list (tab k f)) = .ok true := by
  suffices ∀ xs : List Nat, (∀ i ∈ xs, i < k) →
      allOk (within ds (m + 2) (.tuple [.never, t])) (xs.map fun i => pairOf (atomV i) (f i)) = .ok true from
    this (List.range k) fun _ e => List.mem_range.mp e
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons i xs ih =>
    intro lt
    have put : within ds (m + 2) (.tuple [.never, t]) (pairOf (atomV i) (f i)) = .ok true := by
      change allOk (fun p : Ty × V => within ds (m + 1) p.1 p.2) [(t, f i)] = _
      simp only [allOk, h i (lt i (List.mem_cons_self ..))]
    simp only [List.map_cons, allOk, put]
    exact ih fun _ e => lt _ (List.mem_cons_of_mem _ e)

private theorem set_ok {f : V → Res Bool} : ∀ {vs}, (∀ v ∈ vs, f v = .ok true) → allOk f vs = .ok true
  | [], _ => rfl
  | v :: vs, h => by
    simp only [allOk, h v List.mem_cons_self]
    exact set_ok fun x m => h x (List.mem_cons_of_mem _ m)

theorem check_ok {N} {ds : Defs} :
    ∀ {n t s v w}, check ds n t s = true → Rel N (List.range N) s v w →
      ∀ m, 3 * n ≤ m → within ds m t v = .ok true
  | 0, _, _, _, _, c, _, _, _ => by cases c
  | n + 1, t, s, v, w, c, h, m, le => by
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    unfold check at c
    split at c
    · rfl
    · have yes := List.all_eq_true.mp c v h.2
      cases v <;> first | exact congrArg SourceSem.Res.ok yes | cases yes
    · split at c <;> try cases c
      rename_i ts rest row
      obtain ⟨tag, vs, ws, rfl, _, r⟩ := h
      cases tag with
      | succ => cases r
      | zero =>
        obtain ⟨len, pass⟩ := fields_ok (N := N) (f := check ds n) (g := within ds (m + 2))
          (fun a b => check_ok (n := n) a b (m + 2) (by omega)) c r
        simp only [within, row, Option.bind, nth, len, Nat.beq_refl, ite_true]
        exact pass
    · obtain ⟨tag, vs, ws, rfl, _, r⟩ := h
      cases tag with
      | succ => cases r
      | zero =>
        obtain ⟨len, pass⟩ := fields_ok (N := N) (f := check ds n) (g := within ds (m + 2))
          (fun a b => check_ok (n := n) a b (m + 2) (by omega)) c r
        simp only [within, len, Nat.beq_refl, ite_true]
        exact pass
    · obtain ⟨xs, _, rfl, _, valid, _⟩ := h
      simp only [within]
      apply set_ok
      intro v member
      exact check_ok (n := n) c ((valid.2 v member).2 N (Nat.le_refl _)) (m + 2) (by omega)
    · obtain ⟨f, g, rfl, _, rows⟩ := h
      apply table_ok
      intro i hi
      exact check_ok (n := n) c (rows i i (List.getElem?_range hi)) (m + 1) (by omega)
    · obtain ⟨f, g, rfl, _, rows⟩ := h
      exact table_ok fun i hi => check_ok (n := n) c (rows i hi) (m + 1) (by omega)
    · cases c

end Bounds

def boundsCovered (p : Program) (s : Sh) : Bool :=
  !p.bounded || Bounds.check p.prog.defs 32 p.state s

end F0.V11.Family
