import FamilyExpr

/-!
# One worker's view

A point keeps the shared fields, the worker's entry in each table and those
set members that mention no other worker. Keep fixed sets in their strict
order. For other sets, test membership in the one-worker universe. This ignores
representation order there without assuming that two equal tags have equal payloads.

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

/-- A fixed-key map keeps every key in order. Project the values in a
single traversal instead of looking up each key from the beginning. -/
private def mapEntries (project : V → V) (xs : List V) : List V :=
  xs.map fun
    | .con 0 [k, x] => pairOf k (project x)
    | other => other

private theorem mapEntries_tab (p : V → V) (m : Nat) (f : Nat → V) :
    mapEntries p (tab m f) = tab m (fun j => p (f j)) := by
  simp only [mapEntries, tab, List.map_map]
  rfl

/-- Worker maps are tabulated in population order. Selecting an entry
needs only the position, even when a small view renumbers its worker. -/
private def entryAt (i : Nat) (xs : List V) : V := match xs[i]? with
  | some (.con 0 [_, x]) => x
  | _ => default

private theorem entryAt_tab {i n} (f : Nat → V) (hi : i < n) :
    entryAt i (tab n f) = f i := by
  simp [entryAt, tab, List.getElem?_map, List.getElem?_range hi, pairOf]

mutual
def point (i : Nat) : Sh → V → V
  | .data rs, .con t vs => .con t (pointAt i rs t vs)
  | .keyed _ s, .list xs => .list (mapEntries (point i s) xs)
  | .table s, .list xs => point i s (entryAt i xs)
  | .set s, .list xs => if s.whole then .list xs else
      .list ((values 1 s).filter fun x => mem (instanceAt i s x) xs)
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
    simp only [point, mapEntries_tab]
    apply congrArg V.list
    apply List.map_congr_left
    intro k hk
    have hk := List.mem_range.mp hk
    exact congrArg (pairOf (atomV k)) (point_view W at_ (s := s) o (h k hk))
  | .table s, _, _, o, h => by
    obtain ⟨f, g, rfl, rfl, h⟩ := h
    have hi := W.small _ (List.mem_of_getElem? at_)
    have hj := (List.getElem?_eq_some_iff.mp at_).1
    simp only [point, entryAt_tab _ hi, entryAt_tab _ hj]
    exact point_view W at_ (s := s) o (h j i at_)
  | .set s, _, _, o, h => by
    by_cases c : s.whole = true
    · rw [fixed_set_eq W c h]
      obtain ⟨xs, ys, _, rfl, _⟩ := h
      simp only [point, c, ↓reduceIte]
    obtain ⟨xs, ys, rfl, rfl, _, _, h⟩ := h
    simp only [point, ite_eq_right c]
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

/-- The entries of the top-level worker tables in one point. A pair of
these keys can constrain two workers independently of the shared fields. -/
def tableEntries : List Sh → List V → List V
  | s :: ss, x :: xs =>
    let rest := tableEntries ss xs
    match s with
    | .table _ => x :: rest
    | _ => rest
  | _, _ => []

def tableKey : Sh → V → V
  | .data [ss], .con 0 xs => .list (tableEntries ss xs)
  | _, _ => .list []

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

/-- The one-worker check needs only a nonzero entry for this point. -/
def Peers.has (rows : Peers) (v : V) : Bool := !((rows.lookup v).1 == 0)

def Peers.allow (rows : Peers) (same : Bool) (x y : V) : Bool :=
  let (bit, mask) := rows.lookup x
  if same then !(bit == 0) else !((mask &&& (rows.lookup y).1) == 0)

/-- An extension adds the last worker. Test its own key and its peers
first, before comparing all the old pairs again. -/
def Peers.keep (rows : Peers) (key : V → V) (S : Sh) (N : Nat) (v : V) : Bool :=
  let indices := (List.range N).reverse
  indices.all fun i => indices.all fun j =>
    rows.allow (i == j) (key (point i S v)) (key (point j S v))

theorem Peers.view {N is} {i j x y : Nat} {S : Sh} {v w} (rows : Peers) (key : V → V) (W : Win N is)
    (a : is[i]? = some x) (b : is[j]? = some y) (whole : S.whole = true) (r : Rel N is S v w) :
    rows.allow (x == y) (key (point x S v)) (key (point y S v)) =
      rows.allow (i == j) (key (point i S w)) (key (point j S w)) := by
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
  | workers (rows : Peers)
  | pairs (rows : Peers)
  | split (workers tables : Peers)

/-! ## Starting a replay from its shared fields

A retained positive state contributes a point at worker zero. Erasing
the worker-specific entries of that point gives a view on no workers.
This avoids enumerating every combination of the shared fields. -/

mutual
/-- A flat element of the empty population cannot mention a worker,
even inside a constructor. -/
private theorem empty_rel {N} : ∀ {s : Sh} {v}, s.flat = true → v ∈ values 0 s →
    Rel N [] s (instanceAt 0 s v) v
  | .range .., _, _, m => ⟨rfl, m⟩
  | .bool, _, _, m => by
    simp only [values, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  | .atom, _, _, m => by cases m
  | .data rs, _, h, m => by
    obtain ⟨t, vs, rfl, r⟩ := empty_fields (N := N) (a := 0) h m
    rw [Nat.zero_add]
    exact ⟨t, _, _, rfl, rfl, r⟩
  | .ordered .., _, h, _ | .covered _, _, h, _ => by cases h
  | .table _, _, h, _ | .keyed _ _, _, h, _ | .set _, _, h, _ => by cases h
private theorem empty_fields {N} : ∀ {rs : List (List Sh)} {a v}, Sh.flatRows rs = true → v ∈ valuesAt 0 a rs →
    ∃ t vs, v = .con (a + t) vs ∧ RelAt N [] rs t (fieldsAt 0 rs t vs) vs
  | [], _, _, _, m => by cases m
  | r :: rs, a, _, h, m => by
    have h := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp m with m | m
    · obtain ⟨vs, mv, rfl⟩ := List.mem_map.mp m
      exact ⟨0, vs, rfl, empty_instances (ss := r) h.1 mv⟩
    · obtain ⟨t, vs, k, r⟩ := empty_fields (N := N) (rs := rs) (a := a + 1) h.2 m
      exact ⟨t + 1, vs, by rw [k]; congr 1; omega, r⟩
private theorem empty_instances {N} : ∀ {ss : List Sh} {vs}, Sh.flatAll ss = true → vs ∈ valuesAll 0 ss →
    RelAll N [] ss (instancesAt 0 ss vs) vs
  | [], _, _, m => by
    simp only [valuesAll, List.mem_singleton] at m
    subst m
    exact ⟨rfl, rfl⟩
  | s :: ss, _, h, m => by
    have h := Bool.and_eq_true_iff.mp h
    obtain ⟨v, mv, a⟩ := List.mem_flatMap.mp m
    obtain ⟨vs, mvs, rfl⟩ := List.mem_map.mp a
    exact ⟨_, _, _, _, rfl, rfl, empty_rel (s := s) h.1 mv, empty_instances (ss := ss) h.2 mvs⟩
end

mutual
def shared : Sh → V → V
  | .data rs, .con t vs => .con t (sharedAt rs t vs)
  | .keyed _ s, .list xs => .list (mapEntries (shared s) xs)
  | .table _, _ => .list []
  | .set s, .list xs => if s.whole then .list xs else
      .list (setView s ((values 0 s).filter fun y => mem y xs))
  | _, v => v
def sharedAt : List (List Sh) → Nat → List V → List V
  | [], _, _ => []
  | r :: _, 0, vs => sharedAll r vs
  | _ :: rs, t + 1, vs => sharedAt rs t vs
def sharedAll : List Sh → List V → List V
  | s :: ss, v :: vs => shared s v :: sharedAll ss vs
  | _, _ => []
end

mutual
theorem shared_view {N} : ∀ {s : Sh} {v}, s.whole = true → Fits N s v →
    Rel N [] s v (shared s (point 0 s v))
  | .range .., _, _, h => h
  | .bool, _, _, h => by obtain ⟨b, rfl, _⟩ := h; exact ⟨b, rfl, rfl⟩
  | .atom, _, o, _ | .ordered .., _, o, _ | .covered _, _, o, _ => by cases o
  | .data rs, _, o, h => by
    obtain ⟨t, vs, ws, rfl, e, h⟩ := h
    cases e
    exact ⟨t, _, _, rfl, rfl, sharedAt_view o h⟩
  | .keyed m s, _, o, h => by
    obtain ⟨f, g, rfl, e, h⟩ := h
    simp only [point, shared, mapEntries_tab]
    refine ⟨f, _, rfl, rfl, fun j hj => ?_⟩
    have a := h j hj
    rw [← tab_inj (V.list.inj e) j hj] at a
    exact shared_view (s := s) o a
  | .table _, _, _, h => by
    obtain ⟨f, _, rfl, _⟩ := h
    exact ⟨f, f, rfl, rfl, fun j _ e => by simp at e⟩
  | .set s, _, o, h => by
    have W : Win N [] := ⟨by simp, by simp⟩
    by_cases c : s.whole = true
    · have same := fixed_set_view W c o h
      obtain ⟨_, _, rfl, _⟩ := h
      simpa only [point, shared, c, ↓reduceIte] using same
    obtain ⟨xs, _, rfl, _, vx, _⟩ := h
    simp only [point, shared, ite_eq_right c]
    refine ⟨xs, _, rfl, rfl, vx, ⟨?_, ?_, ordered_setView⟩, fun x y r => ?_⟩
    · rintro rfl
      simp [setView, Sh.whole, values, atoms, Ascending]
    · intro y m
      exact (member_view W o (empty_rel o (List.mem_filter.mp (mem_setView.mp m)).1)).2
    · have hy := rel_values o r
      have one := (member_view W o r).2.2 1 (Nat.zero_le 1)
      have m : y ∈ values 1 s := by simpa using rel_values o one
      have eq := (rel_eq W o r (empty_rel o hy)).mpr rfl
      simp only [mem_setView, List.mem_filter, mem_iff]
      exact ⟨fun a => ⟨hy, m, eq ▸ a⟩, fun a => eq.symm ▸ a.2.2⟩
theorem sharedAt_view {N} : ∀ {rs : List (List Sh)} {t vs}, Sh.wholeRows rs = true →
    RelAt N (List.range N) rs t vs vs → RelAt N [] rs t vs (sharedAt rs t (pointAt 0 rs t vs))
  | [], _, _, _, h => h.elim
  | r :: _, 0, _, o, h => sharedAll_view (ss := r) (Bool.and_eq_true_iff.mp o).1 h
  | _ :: rs, t + 1, _, o, h => sharedAt_view (rs := rs) (t := t) (Bool.and_eq_true_iff.mp o).2 h
theorem sharedAll_view {N} : ∀ {ss : List Sh} {vs}, Sh.wholeAll ss = true →
    RelAll N (List.range N) ss vs vs → RelAll N [] ss vs (sharedAll ss (points 0 ss vs))
  | [], _, _, h => by rw [h.1]; exact ⟨rfl, rfl⟩
  | s :: ss, _, o, h => by
    obtain ⟨v, w, vs, ws, rfl, e, a, b⟩ := h
    cases e
    have o := Bool.and_eq_true_iff.mp o
    exact ⟨_, _, _, _, rfl, rfl, shared_view (s := s) o.1 a, sharedAll_view (ss := ss) o.2 b⟩
end

def Peers.keys : Peers → List V
  | .empty => []
  | .node v _ _ l r => v :: (l.keys ++ r.keys)

/-- Even an ill-formed search tree can return a nonzero bit only for
a stored point. No sorting or uniqueness assumption is needed. -/
private theorem Peers.mem_keys {v : V} : ∀ {rows : Peers}, (rows.lookup v).1 ≠ 0 → v ∈ rows.keys
  | .empty, h => (h rfl).elim
  | .node x b mask l r, h => by
    simp only [Peers.lookup] at h
    simp only [keys, List.mem_cons, List.mem_append]
    split at h
    · exact .inr (.inl (mem_keys (rows := l) h))
    · exact .inl (cmp_eq.mp (by assumption))
    · exact .inr (.inr (mem_keys (rows := r) h))

theorem Peers.has_key {v : V} {rows : Peers} (h : rows.has v = true) : v ∈ rows.keys := by
  simp only [has, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact mem_keys h

end F0.V11.Family
