import FamilyExpr

/-!
# One worker's view

A point keeps the shared fields, the worker's entry in each table and those
set members that mention no other worker. For a set, test membership in the
order of the one-worker universe. This forgets representation order without
assuming that two equal tags have equal payloads.

If a larger view retains this worker, taking the point there gives exactly
the same value. Thus exclusion by a one-worker replay has a witness of width
one. The replay itself is only a proposal. The cutoff check still has to
establish closure under steps by *other* workers as well.
-/

namespace F0.V11.Family

mutual
/-- Interpret a flat element of the one-worker universe at worker i. -/
def instanceAt (i : Nat) : Sh → V → V
  | .atom, _ => atomV i
  | .data rows, .con t vs => .con t (fieldsAt i rows t vs)
  | _, v => v
def fieldsAt (i : Nat) : List (List Sh) → Nat → List V → List V
  | [], _, _ => []
  | r :: _, 0, vs => instancesAt i r vs
  | _ :: rs, t + 1, vs => fieldsAt i rs t vs
def instancesAt (i : Nat) : List Sh → List V → List V
  | s :: ss, v :: vs => instanceAt i s v :: instancesAt i ss vs
  | _, _ => []
end

mutual
theorem instance_rel {N : Nat} {is : List Nat} {j i} (at_ : is[j]? = some i) :
    ∀ {s : Sh} {v}, s.flat = true → v ∈ values 1 s →
      Rel N is s (instanceAt i s v) (instanceAt j s v)
  | .range .., _, _, m => ⟨rfl, m⟩
  | .bool, _, _, m => by
    simp only [values, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  | .atom, _, _, _ => ⟨j, i, at_, rfl, rfl⟩
  | .data rs, _, h, m => by
    obtain ⟨t, vs, rfl, r⟩ := fields_rel (N := N) at_ (a := 0) h m
    rw [Nat.zero_add]
    exact ⟨t, _, _, rfl, rfl, r⟩
  | .ordered .., _, h, _ => by cases h
  | .covered _, _, h, _ => by cases h
  | .table _, _, h, _ | .keyed _ _, _, h, _ | .set _, _, h, _ => by cases h
theorem fields_rel {N : Nat} {is : List Nat} {j i} (at_ : is[j]? = some i) :
    ∀ {rs : List (List Sh)} {a v}, Sh.flatRows rs = true → v ∈ valuesAt 1 a rs →
      ∃ t vs, v = .con (a + t) vs ∧ RelAt N is rs t (fieldsAt i rs t vs) (fieldsAt j rs t vs)
  | [], _, _, _, m => by cases m
  | r :: rs, a, _, h, m => by
    have h := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp m with m | m
    · obtain ⟨vs, mv, rfl⟩ := List.mem_map.mp m
      exact ⟨0, vs, rfl, instances_rel at_ (ss := r) h.1 mv⟩
    · obtain ⟨t, vs, rfl, k⟩ := fields_rel (N := N) at_ (rs := rs) (a := a + 1) h.2 m
      exact ⟨t + 1, vs, by rw [show a + 1 + t = a + (t + 1) by omega], k⟩
theorem instances_rel {N : Nat} {is : List Nat} {j i} (at_ : is[j]? = some i) :
    ∀ {ss : List Sh} {vs}, Sh.flatAll ss = true → vs ∈ valuesAll 1 ss →
      RelAll N is ss (instancesAt i ss vs) (instancesAt j ss vs)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | s :: ss, _, h, m => by
    have h := Bool.and_eq_true_iff.mp h
    obtain ⟨v, mv, a⟩ := List.mem_flatMap.mp m
    obtain ⟨vs, mvs, rfl⟩ := List.mem_map.mp a
    exact ⟨_, _, _, _, rfl, rfl, instance_rel at_ (s := s) h.1 mv, instances_rel at_ (ss := ss) h.2 mvs⟩
end

mutual
def point (i : Nat) : Sh → V → V
  | .data rs, .con t vs => .con t (pointAt i rs t vs)
  | .keyed m s, .list xs => .list (tab m fun j => point i s ((find (atomV j) xs).getD default))
  | .table s, .list xs => point i s ((find (atomV i) xs).getD default)
  | .set s, .list xs => .list ((values 1 s).filter fun x => mem (instanceAt i s x) xs)
  | _, v => v
def pointAt (i : Nat) : List (List Sh) → Nat → List V → List V
  | [], _, _ => []
  | r :: _, 0, vs => points i r vs
  | _ :: rs, t + 1, vs => pointAt i rs t vs
def points (i : Nat) : List Sh → List V → List V
  | s :: ss, v :: vs => point i s v :: points i ss vs
  | _, _ => []
end

mutual
theorem point_view {N is} (W : Win N is) {j i} (at_ : is[j]? = some i) :
    ∀ {s : Sh} {v w}, s.whole = true → Rel N is s v w → point i s v = point j s w
  | .bool, _, _, _, h => by obtain ⟨_, rfl, rfl⟩ := h; rfl
  | .range .., _, _, _, h => h.1
  | .atom, _, _, h, _ => by cases h
  | .data rs, _, _, o, h => by
    obtain ⟨t, vs, ws, rfl, rfl, h⟩ := h
    exact congrArg (V.con t) (pointAt_view W at_ o h)
  | .ordered .., _, _, o, _ => by cases o
  | .covered _, _, _, o, _ => by cases o
  | .keyed m s, _, _, o, h => by
    obtain ⟨f, g, rfl, rfl, h⟩ := h
    simp only [point]
    apply congrArg V.list
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.mp hk
    simp only [tab_from, find_tab (Nat.zero_le k) (by omega : k < 0 + m), Option.getD]
    rw [point_view W at_ (s := s) o (h k hk)]
  | .table s, _, _, o, h => by
    obtain ⟨f, g, rfl, rfl, h⟩ := h
    have hi := W.small _ (List.mem_of_getElem? at_)
    have hj := (List.getElem?_eq_some_iff.mp at_).1
    simp only [point, tab_from, find_tab (Nat.zero_le i) (by omega : i < 0 + N),
      find_tab (Nat.zero_le j) (by omega : j < 0 + is.length), Option.getD]
    exact point_view W at_ (s := s) o (h j i at_)
  | .set s, _, _, o, h => by
    obtain ⟨xs, ys, rfl, rfl, _, _, h⟩ := h
    apply congrArg V.list
    apply List.filter_congr
    intro x hx
    exact mem_same (h _ _ (instance_rel at_ (s := s) o hx))
theorem pointAt_view {N is} (W : Win N is) {j i} (at_ : is[j]? = some i) :
    ∀ {rs : List (List Sh)} {t vs ws}, Sh.wholeRows rs = true → RelAt N is rs t vs ws →
      pointAt i rs t vs = pointAt j rs t ws
  | [], _, _, _, _, h => h.elim
  | r :: _, 0, _, _, o, h => points_view W at_ (ss := r) (Bool.and_eq_true_iff.mp o).1 h
  | _ :: rs, t + 1, _, _, o, h => pointAt_view W at_ (rs := rs) (t := t) (Bool.and_eq_true_iff.mp o).2 h
theorem points_view {N is} (W : Win N is) {j i} (at_ : is[j]? = some i) :
    ∀ {ss : List Sh} {vs ws}, Sh.wholeAll ss = true → RelAll N is ss vs ws → points i ss vs = points j ss ws
  | [], _, _, _, h => by rw [h.1, h.2]; rfl
  | s :: ss, _, _, o, h => by
    obtain ⟨v, w, vs, ws, rfl, rfl, a, b⟩ := h
    have o := Bool.and_eq_true_iff.mp o
    simp only [points, point_view W at_ (s := s) o.1 a, points_view W at_ (ss := ss) o.2 b]
end

/-- A point can occur on its own, and it has a set of possible peers.
The proposer uses a single bit for each distinct point and a mask of bits
for the points seen on *other* workers in the same state. No property of
the tree or the bit assignment is trusted. -/
inductive Peers where
  | empty
  | node (point : V) (bit mask : Nat) (left right : Peers)

def Peers.lookup (v : V) : Peers → Nat × Nat
  | .empty => (0, 0)
  | .node x bit mask left right => match v.cmp x with
    | .lt => lookup v left
    | .eq => (bit, mask)
    | .gt => lookup v right

def Peers.allow (rows : Peers) (same : Bool) (x y : V) : Bool :=
  let (bit, mask) := rows.lookup x
  if same then !(bit == 0) else !((mask &&& (rows.lookup y).1) == 0)

def Peers.keep (rows : Peers) (S : Sh) (N : Nat) (v : V) : Bool :=
  (List.range N).all fun i => (List.range N).all fun j =>
    rows.allow (i == j) (point i S v) (point j S v)

theorem Peers.view {N is} {i j x y : Nat} {S : Sh} {v w} (rows : Peers) (W : Win N is)
    (a : is[i]? = some x) (b : is[j]? = some y) (whole : S.whole = true) (r : Rel N is S v w) :
    rows.allow (x == y) (point x S v) (point y S v) =
      rows.allow (i == j) (point i S w) (point j S w) := by
  rw [point_view W a whole r, point_view W b whole r]
  by_cases e : x = y
  · subst y
    rw [W.unique a b]
    simp
  · have ne : i ≠ j := by
      intro h
      subst j
      exact e (Option.some.inj (a.symm.trans b))
    rw [beq_eq_false_iff_ne.mpr ne, beq_eq_false_iff_ne.mpr e]

/-- Check one of these predicates for closure. The invariant itself is
checked in every case, even when replay rejects unreachable states. -/
inductive Replay where
  | invariants
  | workers (xs : List V)
  | pairs (rows : Peers)

end F0.V11.Family
