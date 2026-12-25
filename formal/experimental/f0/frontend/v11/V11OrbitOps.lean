import V11OrbitEval

/-!
# The operators respect every renaming

`Sim T a b` relates an answer `a` of the evaluator of `V11OrbitEval` to the ordinary answer `b`: a value
to a value related by `T`, a fault to a fault. A gap in `a` says nothing about `b`. Here it is shown for
operators, constructors and patterns, with `T` the renaming of the value.
-/

namespace F0.V11
open SourceSem (Res Gap)

/-! ## Simulation -/

def Sim {α β} (T : α → β → Prop) : Res α → Res β → Prop
  | .ok a, r => ∃ b, r = .ok b ∧ T a b
  | .fault, r => r = .fault
  | .gap _, _ => True

theorem Sim.bind {α β γ δ} {T : α → β → Prop} {S : γ → δ → Prop} {a : Res α} {b : Res β}
    {k : α → Res γ} {l : β → Res δ} (h : Sim T a b) (c : ∀ x y, T x y → Sim S (k x) (l y)) :
    Sim S (a.bind k) (b.bind l) := by
  cases a with
  | ok x => obtain ⟨y, rfl, t⟩ := h; exact c x y t
  | fault => cases h; rfl
  | gap g => trivial

theorem Sim.map {α β γ δ} {T : α → β → Prop} {S : γ → δ → Prop} {a : Res α} {b : Res β}
    {k : α → γ} {l : β → δ} (h : Sim T a b) (c : ∀ x y, T x y → S (k x) (l y)) :
    Sim S (a.bind fun x => .ok (k x)) (b.bind fun y => .ok (l y)) :=
  h.bind fun x y t => ⟨_, rfl, c x y t⟩

theorem Sim.mono {α β} {T S : α → β → Prop} {a : Res α} {b : Res β} (h : Sim T a b)
    (c : ∀ x y, T x y → S x y) : Sim S a b := by
  cases a with
  | ok x => obtain ⟨y, e, t⟩ := h; exact ⟨y, e, c x y t⟩
  | fault => exact h
  | gap g => trivial

/-- The value of the ordinary evaluator is the renamed value. -/
def Ren (σ : List Nat) (p : SV) (v : V) : Prop := v = p.ren (act σ)

abbrev rens (σ : List Nat) (ps : List SV) : List V := ps.map (SV.ren (act σ))

/-- The renaming is one of the group. -/
structure In (G : Group) (σ : List Nat) : Prop where
  all : G.elems = perms G.size
  perm : σ.Perm (List.range G.size)

theorem In.mem {G σ} (i : In G σ) : σ ∈ G.elems := by rw [i.all]; exact mem_perms.mpr i.perm

theorem In.undoes {G σ} (i : In G σ) : Undoes G.size (act σ) (act (undo σ)) := act_undoes i.perm

/-! ## Shapes -/

mutual
theorem same_shape : ∀ {s t : Shape}, s.same t = true → s = t
  | .plain, t, h => by cases t <;> first | rfl | cases h
  | .atom, t, h => by cases t <;> first | rfl | cases h
  | .con a, t, h => by
    cases t with
    | con b => exact congrArg _ (same_rows h)
    | _ => cases h
  | .seq a, t, h => by
    cases t with
    | seq b => exact congrArg _ (same_shape (s := a) h)
    | _ => cases h
  | .set a, t, h => by
    cases t with
    | set b => exact congrArg _ (same_shape (s := a) h)
    | _ => cases h
  | .map a b, t, h => by
    cases t with
    | map c d =>
      simp only [Shape.same, Bool.and_eq_true] at h
      rw [same_shape (s := a) h.1, same_shape (s := b) h.2]
    | _ => cases h
theorem same_rows : ∀ {a b : List (List Shape)}, sameRows a b = true → a = b
  | [], b, h => by cases b <;> first | rfl | cases h
  | a :: as, b, h => by
    cases b with
    | nil => cases h
    | cons b bs =>
      simp only [sameRows, Bool.and_eq_true] at h
      rw [same_args (a := a) h.1, same_rows (a := as) h.2]
theorem same_args : ∀ {a b : List Shape}, sameArgs a b = true → a = b
  | [], b, h => by cases b <;> first | rfl | cases h
  | a :: as, b, h => by
    cases b with
    | nil => cases h
    | cons b bs =>
      simp only [sameArgs, Bool.and_eq_true] at h
      rw [same_shape (s := a) h.1, same_args (a := as) h.2]
end

theorem isPlain_eq {s : Shape} (h : s.isPlain = true) : s = .plain := by
  cases s <;> first | rfl | cases h

theorem castable_ren {G s t v σ} (i : In G σ) (h : castable G s t v = true) :
    s.ren (act σ) v = t.ren (act σ) v := by
  simp only [castable, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · rw [same_shape h]
  · exact same_iff.mp (h σ i.mem)

theorem unite_ren {G ps u σ} (i : In G σ) (h : unite G ps = some u) :
    ∀ p ∈ ps, p.ren (act σ) = u.ren (act σ) p.2 := by
  unfold unite at h
  dsimp only at h
  split at h
  · rename_i c
    cases h
    exact fun p m => castable_ren i (List.all_eq_true.mp c p m)
  · cases h

theorem unite_map {G ps u σ} (i : In G σ) (h : unite G ps = some u) :
    rens σ ps = (ps.map (·.2)).map (u.ren (act σ)) := by
  rw [List.map_map]
  exact List.map_congr_left fun p m => unite_ren i h p m

theorem ren_bool {f s b} : Shape.ren f s (.bool b) = .bool b := by cases s <;> rfl
theorem ren_int {f s z} : Shape.ren f s (.int z) = .int z := by cases s <;> rfl

theorem ren_seq {f w xs} : (mkSeq w).ren f (.list xs) = .list (xs.map (w.ren f)) := by
  unfold mkSeq
  split
  · rename_i h
    rw [isPlain_eq h, ren_plain, List.map_congr_left fun x _ => ren_plain (v := x), List.map_id']
  · rfl

theorem ren_mkSet {f w xs} : (mkSet w).ren f (.list (toSet xs)) = .list (toSet (xs.map (w.ren f))) := by
  unfold mkSet
  split
  · rename_i h
    rw [isPlain_eq h, ren_plain, List.map_congr_left fun x _ => ren_plain (v := x), List.map_id']
  · simp only [Shape.ren, toSet_map_toSet]

theorem ren_list {f} {s : Shape} {xs : List V} : ∃ ys, s.ren f (.list xs) = .list ys := by
  cases s <;> exact ⟨_, rfl⟩

theorem map_plain {f} : ∀ {vs : List V}, (vs.map ((.plain, ·) : V → SV)).map (SV.ren f) = vs
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, map_plain (vs := vs), SV.ren, ren_plain]

theorem shaped_ren {f} : ∀ {ss vs}, (shaped ss vs).map (SV.ren f) = renArgs f ss vs
  | [], [] => rfl
  | [], _ :: _ => map_plain
  | _ :: _, [] => rfl
  | s :: ss, v :: vs => by simp only [shaped, renArgs, List.map_cons, shaped_ren (ss := ss)]; rfl

theorem rowOf_ren {f} : ∀ {rows i vs}, renArgs f (rowOf rows i) vs = renRow f rows i vs
  | [], _, vs => by cases vs <;> rfl
  | _ :: _, 0, _ => rfl
  | _ :: rs, i + 1, _ => rowOf_ren (rows := rs)

theorem args_ren {f rows i vs} : (shaped (rowOf rows i) vs).map (SV.ren f) = renRow f rows i vs := by
  rw [shaped_ren, rowOf_ren]

theorem row_at {f ss vs} : ∀ i, renRow f (List.replicate i [] ++ [ss]) i vs = renArgs f ss vs
  | 0 => rfl
  | i + 1 => by simp only [List.replicate_succ, List.cons_append, renRow, row_at i]

theorem renArgs_zip {f} : ∀ {ps : List SV}, renArgs f (ps.map (·.1)) (ps.map (·.2)) = ps.map (SV.ren f)
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, renArgs, renArgs_zip (ps := ps)]; rfl

theorem plains_ren {σ} : ∀ {ps}, plains ps = true → rens σ ps = ps.map (·.2)
  | [], _ => rfl
  | p :: ps, h => by
    simp only [plains, Bool.and_eq_true] at h
    simp only [rens, List.map_cons, SV.ren, isPlain_eq h.1, ren_plain, List.cons.injEq, true_and]
    exact plains_ren h.2

theorem conO_ren {σ i ps} : (conO i ps).ren (act σ) = .con i (rens σ ps) := by
  unfold conO SV.ren
  split
  · rename_i h; rw [ren_plain, plains_ren h]
  · simp only [Shape.ren, row_at, renArgs_zip]

theorem listO_ren {G σ ps} (i : In G σ) : Sim (Ren σ) (listO G ps) (.ok (.list (rens σ ps))) := by
  unfold listO
  split
  · rename_i u h
    exact ⟨_, rfl, by simp only [Ren, SV.ren, ren_seq, unite_map i h]⟩
  · trivial

/-! ## Sets under a renaming -/

section
variable {G : Group} {σ : List Nat} (i : In G σ)
include i

theorem inj_on {s : Shape} {x y} (hx : s.fits G.size x = true) (hy : s.fits G.size y = true) :
    s.ren (act σ) x = s.ren (act σ) y ↔ x = y := ⟨i.undoes.inj hx hy, congrArg _⟩

theorem mem_ren {w : Shape} {x : V} {xs : List V} (hx : w.fits G.size x = true)
    (hs : ∀ y ∈ xs, w.fits G.size y = true) :
    w.ren (act σ) x ∈ xs.map (w.ren (act σ)) ↔ x ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨y, m, e⟩; exact (inj_on i (hs y m) hx).mp e ▸ m
  · exact fun m => ⟨x, m, rfl⟩

theorem nodup_ren {w : Shape} {xs : List V} (hs : ∀ y ∈ xs, w.fits G.size y = true) (n : xs.Nodup) :
    (xs.map (w.ren (act σ))).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have k := List.nodup_cons.mp n
    have hs' := fun y m => hs y (List.mem_cons_of_mem _ m)
    refine List.nodup_cons.mpr ⟨fun m => k.1 ?_, ih hs' k.2⟩
    exact (mem_ren i (hs x (by simp)) hs').mp m

omit i in
theorem filter_ren {w : Shape} {xs : List V} {p q : V → Bool}
    (h : ∀ x ∈ xs, q (w.ren (act σ) x) = p x) :
    (toSet (xs.map (w.ren (act σ)))).filter q = toSet ((xs.filter p).map (w.ren (act σ))) := by
  refine ascending_ext (ascending_filter _ (toSet_ascending _)) (toSet_ascending _) fun v => ?_
  simp only [List.mem_filter, mem_toSet, List.mem_map]
  constructor
  · rintro ⟨⟨x, m, rfl⟩, k⟩; exact ⟨x, ⟨m, h x m ▸ k⟩, rfl⟩
  · rintro ⟨x, ⟨m, k⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, (h x m).trans k⟩

end

theorem mem_eq {x y : V} {xs ys} (h : x ∈ xs ↔ y ∈ ys) : mem x xs = mem y ys := by
  rw [Bool.eq_iff_iff, mem_iff, mem_iff, h]

theorem perm_toSet {xs : List V} (n : xs.Nodup) : (toSet xs).Perm xs :=
  (List.perm_ext_iff_of_nodup (ascending_nodup (toSet_ascending _)) n).mpr fun _ => mem_toSet

/-! ## Two values at one shape -/

theorem pairUp_ren {G σ} (i : In G σ) {a b u} (h : pairUp G a b = .ok u) :
    a.ren (act σ) = u.ren (act σ) a.2 ∧ b.ren (act σ) = u.ren (act σ) b.2 ∧
      u.fits G.size a.2 = true ∧ u.fits G.size b.2 = true := by
  unfold pairUp at h
  split at h
  · rename_i w e
    split at h
    · rename_i c
      cases h
      rw [Bool.and_eq_true] at c
      exact ⟨unite_ren i e a (by simp), unite_ren i e b (by simp), c.1, c.2⟩
    · cases h
  · cases h

/-- Continue with the common shape. Without one there is no answer. -/
theorem pairUp_sim {G a b β} {T : SV → β → Prop} {k : Shape → Res SV} {r : Res β}
    (c : ∀ u, pairUp G a b = .ok u → Sim T (k u) r) : Sim T ((pairUp G a b).bind k) r := by
  cases h : pairUp G a b with
  | ok u => exact c u h
  | fault => unfold pairUp at h; repeat' first | contradiction | split at h
  | gap g => trivial

/-- An operator, given values with shapes, against the ordinary one, given the renamed values. -/
abbrev Follows (G : Group) (σ : List Nat) (f : List SV → Res SV) (g : List V → Res V) : Prop :=
  In G σ → ∀ ps, Sim (Ren σ) (f ps) (g (rens σ ps))

theorem ok_plain {σ v} : Sim (Ren σ) (.ok (.plain, v)) (.ok v) := ⟨v, rfl, ren_plain.symm⟩

theorem eqO_ren {G σ} (neg : Bool) : Follows G σ (eqO G neg)
    (opTwo fun a b => .ok (.bool (if neg then !a.same b else a.same b))) := by
  intro i ps
  unfold eqO
  split
  · rename_i a b
    refine pairUp_sim fun u h => ?_
    obtain ⟨ea, eb, fa, fb⟩ := pairUp_ren i h
    have : (a.ren (act σ)).same (b.ren (act σ)) = a.2.same b.2 := by
      rw [Bool.eq_iff_iff, same_iff, same_iff, ea, eb, inj_on i fa fb]
    simp only [rens, List.map_cons, List.map_nil, opTwo, this]
    exact ok_plain
  · trivial

theorem setsO_ren {G σ k g}
    (c : In G σ → ∀ (w : Shape) xs ys, Ascending xs → Ascending ys →
      (∀ x ∈ xs, w.fits G.size x = true) → (∀ y ∈ ys, w.fits G.size y = true) →
      Sim (Ren σ) (.ok (k w xs ys))
        (g (toSet (xs.map (w.ren (act σ)))) (toSet (ys.map (w.ren (act σ)))))) :
    Follows G σ (setsO G k) (opLists g) := by
  intro i ps
  unfold setsO
  split
  · rename_i s xs t ys
    refine pairUp_sim fun u h => ?_
    obtain ⟨ea, eb, fa, fb⟩ := pairUp_ren i h
    split
    · rename_i w
      obtain ⟨_, e, up, fx⟩ := fits_set.mp fa
      cases e
      obtain ⟨_, e, up', fy⟩ := fits_set.mp fb
      cases e
      simp only [rens, List.map_cons, List.map_nil, ea, eb, Shape.ren, opLists]
      exact c i w xs ys up up' fx fy
    · trivial
  · trivial

theorem union_ren {G σ} : Follows G σ (setsO G fun w xs ys => (.set w, .list (toSet (xs ++ ys))))
    (opLists fun xs ys => .ok (.list (toSet (xs ++ ys)))) :=
  setsO_ren fun _ w xs ys _ _ _ _ => ⟨_, rfl, by
    simp only [Ren, SV.ren, Shape.ren, toSet_map_toSet, List.map_append, V.list.injEq]
    exact toSet_eq_iff.mpr fun v => by simp only [List.mem_append, mem_toSet]⟩

theorem inter_ren {G σ} : Follows G σ (setsO G fun w xs ys => (.set w, .list (xs.filter (mem · ys))))
    (opLists fun xs ys => .ok (.list (xs.filter (mem · ys)))) :=
  setsO_ren fun i w xs ys _ _ fx fy => ⟨_, rfl, by
    simp only [Ren, SV.ren, Shape.ren, V.list.injEq]
    exact filter_ren fun x m => mem_eq (mem_toSet.trans (mem_ren i (fx x m) fy))⟩

theorem diff_ren {G σ} :
    Follows G σ (setsO G fun w xs ys => (.set w, .list (xs.filter fun x => !mem x ys)))
      (opLists fun xs ys => .ok (.list (xs.filter fun x => !mem x ys))) :=
  setsO_ren fun i w xs ys _ _ fx fy => ⟨_, rfl, by
    simp only [Ren, SV.ren, Shape.ren, V.list.injEq]
    exact filter_ren fun x m =>
      congrArg (!·) (mem_eq (mem_toSet.trans (mem_ren i (fx x m) fy)))⟩

theorem subset_ren {G σ} : Follows G σ (setsO G fun _ xs ys => (.plain, .bool (xs.all (mem · ys))))
    (opLists fun xs ys => .ok (.bool (xs.all (mem · ys)))) :=
  setsO_ren fun i w xs ys _ _ fx fy => by
    have : (toSet (xs.map (w.ren (act σ)))).all (mem · (toSet (ys.map (w.ren (act σ))))) =
        xs.all (mem · ys) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, mem_iff, mem_toSet, List.mem_map]
      constructor
      · intro h x m
        exact (mem_ren i (fx x m) fy).mp (List.mem_map.mpr (h _ ⟨x, m, rfl⟩))
      · rintro h _ ⟨x, m, rfl⟩
        exact ⟨x, h x m, rfl⟩
    rw [this]
    exact ok_plain

theorem memO_ren {G σ} : Follows G σ (memO G) (apply .mem) := by
  intro i ps
  unfold memO
  split
  · rename_i s x t xs
    refine pairUp_sim fun u h => ?_
    obtain ⟨ea, eb, fa, fb⟩ := pairUp_ren i h
    have head : ∀ w : Shape, (u = .set w ∨ u = .seq w) → s.ren (act σ) x = w.ren (act σ) x := by
      intro w e
      rcases e with rfl | rfl <;> cases t <;>
        simpa [SV.ren, single, Shape.ren, toSet, insert] using ea
    split
    · rename_i w
      obtain ⟨_, e, _, fx⟩ := fits_set.mp fa
      cases e
      obtain ⟨_, e, _, fy⟩ := fits_set.mp fb
      cases e
      simp only [SV.ren] at eb
      simp only [rens, List.map_cons, List.map_nil, SV.ren, eb, head w (.inl rfl), apply, opTwo, Shape.ren]
      rw [mem_eq (mem_toSet.trans (mem_ren i (fx x (by simp)) fy))]
      exact ok_plain
    · rename_i w
      obtain ⟨_, e, fx⟩ := fits_seq.mp fa
      cases e
      obtain ⟨_, e, fy⟩ := fits_seq.mp fb
      cases e
      simp only [SV.ren] at eb
      simp only [rens, List.map_cons, List.map_nil, SV.ren, eb, head w (.inr rfl), apply, opTwo, Shape.ren]
      rw [mem_eq (mem_ren i (fx x (by simp)) fy)]
      exact ok_plain
    · trivial
  · trivial

/-! ## Tables under a renaming -/

section
variable {G : Group} {σ : List Nat} (i : In G σ) {k v : Shape} {ps : List V} (t : Table ps)
  (h : ∀ a b, pairOf a b ∈ ps → k.fits G.size a = true ∧ v.fits G.size b = true)
include i t h

theorem mem_table {a y} (ha : k.fits G.size a = true) :
    pairOf (k.ren (act σ) a) y ∈ toSet (ps.map (entryWith (k.ren (act σ)) (v.ren (act σ)))) ↔
      ∃ b, pairOf a b ∈ ps ∧ v.ren (act σ) b = y := by
  rw [mem_toSet, mem_entries t.pairs]
  constructor
  · rintro ⟨c, b, m, e, rfl⟩
    exact ⟨b, (inj_on i (h c b m).1 ha).mp e ▸ m, rfl⟩
  · rintro ⟨b, m, rfl⟩
    exact ⟨a, b, m, rfl, rfl⟩

theorem table_ren :
    Table (toSet (ps.map (entryWith (k.ren (act σ)) (v.ren (act σ))))) := by
  refine ⟨fun p m => entries_pairs t.pairs p (mem_toSet.mp m), fun x y y' m m' => ?_⟩
  obtain ⟨a, b, l, rfl, rfl⟩ := (mem_entries t.pairs).mp (mem_toSet.mp m)
  obtain ⟨b', l', rfl⟩ := (mem_table i t h (h a b l).1).mp m'
  rw [t.single a b b' l l']

theorem entries_nodup (n : ps.Nodup) :
    (ps.map (entryWith (k.ren (act σ)) (v.ren (act σ)))).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    have m := List.nodup_cons.mp n
    have t' : Table ps := ⟨fun q l => t.pairs q (List.mem_cons_of_mem _ l), fun a b b' l l' =>
      t.single a b b' (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ l')⟩
    have h' := fun a b l => h a b (List.mem_cons_of_mem _ l)
    refine List.nodup_cons.mpr ⟨fun l => m.1 ?_, ih t' h' m.2⟩
    obtain ⟨a, b, rfl⟩ := t.pairs p (by simp)
    obtain ⟨c, d, l2, ec, ed⟩ := (mem_entries t'.pairs).mp l
    have hp := h a b (by simp)
    have fc := h' c d l2
    have ec := (inj_on i fc.1 hp.1).mp ec
    have ed := (inj_on i fc.2 hp.2).mp ed
    subst ec ed
    exact l2

end

theorem find_iff {k v : V} : ∀ {ps}, Table ps → (find k ps = some v ↔ pairOf k v ∈ ps)
  | [], _ => by simp [find]
  | p :: ps, t => by
    obtain ⟨a, b, rfl⟩ := t.pairs p (by simp)
    have t' : Table ps := ⟨fun q l => t.pairs q (List.mem_cons_of_mem _ l), fun a b b' l l' =>
      t.single a b b' (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ l')⟩
    rw [find_cons]
    split
    · rename_i e
      subst e
      constructor
      · intro e; cases e; simp
      · intro m; rw [t.single k b v (by simp) m]
    · rename_i ne
      rw [find_iff t', List.mem_cons, pair_inj]
      simp [ne]

theorem find_ren {G σ} (i : In G σ) {k v : Shape} {ps a} (t : Table ps)
    (h : ∀ a b, pairOf a b ∈ ps → k.fits G.size a = true ∧ v.fits G.size b = true)
    (ha : k.fits G.size a = true) :
    find (k.ren (act σ) a) (toSet (ps.map (entryWith (k.ren (act σ)) (v.ren (act σ))))) =
      (find a ps).map (v.ren (act σ)) := by
  refine Option.ext fun y => ?_
  rw [find_iff (table_ren i t h), mem_table i t h ha, Option.map_eq_some_iff]
  simp only [find_iff t]

theorem mem_put {k v : V} : ∀ {ps : List V}, Ascending (keysOf ps) → (∀ p ∈ ps, ∃ a b, p = pairOf a b) →
    ∀ a b, pairOf a b ∈ put k v ps ↔ (a = k ∧ b = v) ∨ (a ≠ k ∧ pairOf a b ∈ ps)
  | [], _, _, a, b => by simp [put, pair_inj]
  | p :: ps, up, pairs, a, b => by
    obtain ⟨c, d, rfl⟩ := pairs p (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun q l => pairs q (List.mem_cons_of_mem _ l)
    have up' : (∀ w ∈ keysOf ps, V.cmp c w = .lt) ∧ Ascending (keysOf ps) := up
    have low : ∀ x y, pairOf x y ∈ ps → V.cmp c x = .lt := fun x y m =>
      up'.1 x ((mem_keysOf rest).mpr ⟨y, m⟩)
    rw [put_cons]
    split
    · rename_i lt
      have ne : ∀ x y, pairOf x y ∈ pairOf c d :: ps → x ≠ k := by
        intro x y m e
        subst e
        rcases List.mem_cons.mp m with m | m
        · rw [(pair_inj.mp m).1] at lt; exact cmp_irrefl lt
        · exact cmp_irrefl (cmp_trans lt (low x y m))
      rw [List.mem_cons, pair_inj]
      exact or_congr_right ⟨fun m => ⟨ne a b m, m⟩, (·.2)⟩
    · rename_i eq
      have eq := cmp_eq.mp eq
      subst eq
      rw [List.mem_cons, List.mem_cons, pair_inj, pair_inj]
      constructor
      · rintro (e | m)
        · exact .inl e
        · exact .inr ⟨fun e => cmp_irrefl (e ▸ low a b m), .inr m⟩
      · rintro (e | ⟨ne, e | m⟩)
        · exact .inl e
        · exact absurd e.1 ne
        · exact .inr m
    · rename_i gt
      have ne : c ≠ k := fun e => by rw [e, cmp_refl] at gt; cases gt
      rw [List.mem_cons, List.mem_cons, pair_inj, mem_put up'.2 rest]
      constructor
      · rintro (⟨rfl, rfl⟩ | e | ⟨n, m⟩)
        · exact .inr ⟨ne, .inl ⟨rfl, rfl⟩⟩
        · exact .inl e
        · exact .inr ⟨n, .inr m⟩
      · rintro (e | ⟨n, e | m⟩)
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr ⟨n, m⟩)

theorem put_pairs {k v : V} : ∀ {ps : List V}, (∀ p ∈ ps, ∃ a b, p = pairOf a b) →
    ∀ p ∈ put k v ps, ∃ a b, p = pairOf a b
  | [], _, p, m => by simp only [put, List.mem_singleton] at m; exact ⟨k, v, m⟩
  | q :: ps, pairs, p, m => by
    obtain ⟨c, d, rfl⟩ := pairs q (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun q l => pairs q (List.mem_cons_of_mem _ l)
    rw [put_cons] at m
    split at m
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, _, rfl⟩
      · exact pairs p m
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, _, rfl⟩
      · exact rest p m
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, _, rfl⟩
      · exact put_pairs rest p m

theorem put_ascending {k v : V} : ∀ {ps : List V}, Ascending (keysOf ps) →
    (∀ p ∈ ps, ∃ a b, p = pairOf a b) → Ascending (keysOf (put k v ps))
  | [], _, _ => ⟨by simp, trivial⟩
  | p :: ps, up, pairs => by
    obtain ⟨c, d, rfl⟩ := pairs p (by simp)
    have rest : ∀ p ∈ ps, ∃ a b, p = pairOf a b := fun q l => pairs q (List.mem_cons_of_mem _ l)
    have up' : (∀ w ∈ keysOf ps, V.cmp c w = .lt) ∧ Ascending (keysOf ps) := up
    rw [put_cons]
    split
    · rename_i lt
      refine ⟨fun x m => ?_, up⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · exact cmp_trans lt (up'.1 x m)
    · rename_i eq
      have eq := cmp_eq.mp eq
      subst eq
      exact up'
    · rename_i gt
      refine ⟨fun x m => ?_, put_ascending up'.2 rest⟩
      obtain ⟨y, m⟩ := (mem_keysOf (put_pairs rest)).mp m
      rcases (mem_put up'.2 rest x y).mp m with ⟨rfl, _⟩ | ⟨_, m⟩
      · rw [← cmp_swap, gt]; rfl
      · exact up'.1 x ((mem_keysOf rest).mpr ⟨y, m⟩)

theorem list_pairs_ext {xs ys : List V} (up : Ascending xs) (up' : Ascending ys)
    (h : ∀ p ∈ xs, ∃ a b, p = pairOf a b) (h' : ∀ p ∈ ys, ∃ a b, p = pairOf a b)
    (e : ∀ a b, pairOf a b ∈ xs ↔ pairOf a b ∈ ys) : xs = ys :=
  ascending_ext up up' fun p => by
    constructor
    · intro m; obtain ⟨a, b, rfl⟩ := h p m; exact (e a b).mp m
    · intro m; obtain ⟨a, b, rfl⟩ := h' p m; exact (e a b).mpr m

/-- What `tableO` gives: the table and the key, read at the shapes `k` and `v`. -/
structure IsTable (G : Group) (σ : List Nat) (m a : SV) (k v : Shape) (ps : List V) : Prop where
  up : Ascending ps
  table : Table ps
  each : ∀ a b, pairOf a b ∈ ps → k.fits G.size a = true ∧ v.fits G.size b = true
  whole : m.ren (act σ) = .list (toSet (ps.map (entryWith (k.ren (act σ)) (v.ren (act σ)))))
  key : a.ren (act σ) = k.ren (act σ) a.2
  fits : k.fits G.size a.2 = true

theorem tableO_sim {G σ m key w β} (i : In G σ) {T : SV → β → Prop}
    {c : Shape × Shape × List V → Res SV} {r : Res β}
    (h : ∀ k v ps, IsTable G σ m key k v ps → Sim T (c (k, v, ps)) r) :
    Sim T ((tableO G m key w).bind c) r := by
  unfold tableO
  split
  · rename_i k v ps _ e
    split
    · rename_i a
      simp only [Bool.and_eq_true] at a
      obtain ⟨cm, ck, fm, fk⟩ := a
      rw [e] at cm fm
      obtain ⟨_, e', up, t, each⟩ := fits_map.mp fm
      cases e'
      refine h k v ps ⟨up, t, each, ?_, castable_ren i ck, fk⟩
      unfold SV.ren
      rw [e, castable_ren i cm]
      rfl
    · trivial
  · trivial

theorem orFaultO_ren {σ v} {x : Option V} :
    Sim (Ren σ) (orFaultO v x) (orFault (x.map (v.ren (act σ)))) := by
  cases x with
  | none => rfl
  | some x => exact ⟨_, rfl, rfl⟩

theorem getO_ren {G σ} : Follows G σ (getO G) (apply .get) := by
  intro i ps
  unfold getO
  split
  · refine tableO_sim i fun k v ps t => ?_
    simp only [rens, List.map_cons, List.map_nil, t.whole, t.key, apply, opListWith,
      find_ren i t.table t.each t.fits]
    exact orFaultO_ren
  · trivial

theorem hasKeyO_ren {G σ} : Follows G σ (hasKeyO G) (apply .hasKey) := by
  intro i ps
  unfold hasKeyO
  split
  · refine tableO_sim i fun k v ps t => ?_
    simp only [rens, List.map_cons, List.map_nil, t.whole, t.key, apply, opListWith,
      find_ren i t.table t.each t.fits, Option.isSome_map]
    exact ok_plain
  · trivial

theorem without_eq {ps : List V} {k a b} :
    pairOf a b ∈ without ps k ↔ pairOf a b ∈ ps ∧ a ≠ k := by
  unfold without
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [pairOf, Bool.not_eq_true']
  constructor
  · rintro e rfl; rw [same_iff.mpr rfl] at e; cases e
  · intro ne
    cases e : k.same a
    · rfl
    · exact absurd (same_iff.mp e).symm ne

theorem removeO_ren {G σ} : Follows G σ (removeO G) (apply .remove) := by
  intro i ps
  unfold removeO
  split
  · rename_i m key
    refine tableO_sim i fun k v ps t => ?_
    simp only [rens, List.map_cons, List.map_nil, t.whole, t.key, apply, opListWith]
    refine ⟨_, rfl, ?_⟩
    simp only [Ren, SV.ren, Shape.ren, V.list.injEq]
    have pairs := (table_ren i t.table t.each).pairs
    have sub : ∀ p ∈ without ps key.2, p ∈ ps := fun p m => (List.mem_filter.mp m).1
    have pairs' := fun p m => t.table.pairs p (sub p m)
    refine list_pairs_ext (ascending_filter _ (toSet_ascending _)) (toSet_ascending _)
      (fun p m => pairs p (List.mem_filter.mp m).1)
      (fun p m => entries_pairs pairs' p (mem_toSet.mp m)) fun a b => ?_
    rw [without_eq, mem_toSet, mem_toSet, mem_entries t.table.pairs, mem_entries pairs']
    constructor
    · rintro ⟨⟨c, d, l, rfl, rfl⟩, ne⟩
      exact ⟨c, d, without_eq.mpr ⟨l, fun e => ne (congrArg _ e)⟩, rfl, rfl⟩
    · rintro ⟨c, d, l, rfl, rfl⟩
      obtain ⟨l, ne⟩ := without_eq.mp l
      exact ⟨⟨c, d, l, rfl, rfl⟩, fun e => ne ((inj_on i (t.each c d l).1 t.fits).mp e)⟩
  · trivial

theorem putO_ren {G σ} : Follows G σ (putO G) (apply .put) := by
  intro i ps
  unfold putO
  split
  · rename_i m key x
    refine tableO_sim i fun k v ps t => ?_
    dsimp only
    split
    · rename_i c
      rw [Bool.and_eq_true] at c
      have ex : x.ren (act σ) = v.ren (act σ) x.2 := castable_ren i c.1
      simp only [rens, List.map_cons, List.map_nil, t.whole, t.key, ex, apply, opPut]
      refine ⟨_, rfl, ?_⟩
      simp only [Ren, SV.ren, Shape.ren, V.list.injEq]
      have t' := table_ren i t.table t.each
      have up := (keys_ascending t.table.pairs).mpr ⟨t.up, t.table⟩
      have up' := (keys_ascending t'.pairs).mpr ⟨toSet_ascending _, t'⟩
      have pairs := put_pairs (k := key.2) (v := x.2) t.table.pairs
      refine list_pairs_ext ((keys_ascending (put_pairs t'.pairs)).mp (put_ascending up' t'.pairs)).1
        (toSet_ascending _) (put_pairs t'.pairs)
        (fun p m => entries_pairs pairs p (mem_toSet.mp m)) fun a b => ?_
      rw [mem_put up' t'.pairs, mem_toSet, mem_toSet, mem_entries t.table.pairs, mem_entries pairs]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨ne, c, d, l, rfl, rfl⟩)
        · exact ⟨_, _, (mem_put up t.table.pairs _ _).mpr (.inl ⟨rfl, rfl⟩), rfl, rfl⟩
        · exact ⟨c, d, (mem_put up t.table.pairs _ _).mpr (.inr ⟨fun e => ne (congrArg _ e), l⟩),
            rfl, rfl⟩
      · rintro ⟨c, d, l, rfl, rfl⟩
        rcases (mem_put up t.table.pairs _ _).mp l with ⟨rfl, rfl⟩ | ⟨ne, l⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨fun e => ne ((inj_on i (t.each c d l).1 t.fits).mp e), c, d, l, rfl, rfl⟩
    · trivial
  · trivial

theorem keysO_ren {G σ} : Follows G σ (keysO G) (apply .keys) := by
  intro i ps
  unfold keysO
  split
  · rename_i k v ps
    split
    · rename_i c
      obtain ⟨_, e, up, t, each⟩ := fits_map.mp c
      cases e
      refine ⟨_, rfl, ?_⟩
      simp only [Ren, SV.ren, Shape.ren, V.list.injEq]
      have t' := table_ren i t each
      refine ascending_ext ((keys_ascending t'.pairs).mpr ⟨toSet_ascending _, t'⟩)
        (toSet_ascending _) fun x => ?_
      rw [mem_keysOf t'.pairs, mem_toSet, List.mem_map]
      simp only [mem_toSet, mem_entries t.pairs, mem_keysOf t.pairs]
      constructor
      · rintro ⟨y, a, b, m, rfl, rfl⟩; exact ⟨a, ⟨b, m⟩, rfl⟩
      · rintro ⟨a, ⟨b, m⟩, rfl⟩; exact ⟨_, a, b, m, rfl, rfl⟩
    · trivial
  · trivial

/-! ## Lengths, sequences and fields -/

theorem lenO_ren {G σ} : Follows G σ (lenO G) (apply .len) := by
  intro i ps
  unfold lenO
  split
  · simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList, List.length_map]
    exact ok_plain
  · rename_i w xs
    split
    · rename_i c
      obtain ⟨_, e, up, fx⟩ := fits_set.mp c
      cases e
      simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList,
        length_toSet (nodup_ren i fx (ascending_nodup up)), List.length_map]
      exact ok_plain
    · trivial
  · rename_i k v xs
    split
    · rename_i c
      obtain ⟨_, e, up, t, each⟩ := fits_map.mp c
      cases e
      simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList,
        length_toSet (entries_nodup i t each (ascending_nodup up)), List.length_map]
      exact ok_plain
    · trivial
  · trivial

theorem isEmpty_congr {α β} {xs : List α} {ys : List β} (h : xs = [] ↔ ys = []) :
    xs.isEmpty = ys.isEmpty := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, h]

theorem toSet_nil {xs} : toSet xs = [] ↔ xs = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_toSet]

theorem isEmptyO_ren {G σ} : Follows G σ isEmptyO (apply .isEmpty) := by
  intro _ ps
  unfold isEmptyO
  split
  · simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList]
    rw [isEmpty_congr List.map_eq_nil_iff]
    exact ok_plain
  · simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList]
    rw [isEmpty_congr (toSet_nil.trans List.map_eq_nil_iff)]
    exact ok_plain
  · simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList]
    rw [isEmpty_congr (toSet_nil.trans List.map_eq_nil_iff)]
    exact ok_plain
  · trivial

theorem concatO_ren {G σ} : Follows G σ (concatO G) (apply .concat) := by
  intro i ps
  unfold concatO
  split
  · split
    · rename_i s xs t ys _ w h
      have ea := unite_ren i h (s, .list xs) (by simp)
      have eb := unite_ren i h (t, .list ys) (by simp)
      simp only [rens, List.map_cons, List.map_nil, ea, eb, Shape.ren, apply, opLists]
      exact ⟨_, rfl, by simp only [Ren, SV.ren, Shape.ren, List.map_append]⟩
    · trivial
  · trivial

theorem pushO_ren {G σ} : Follows G σ (pushO G) (apply .push) := by
  intro i ps
  unfold pushO
  split
  · split
    · rename_i s xs t x _ w h
      have ea := unite_ren i h (s, .list xs) (by simp)
      have eb := unite_ren i h (.seq t, .list [x]) (by simp)
      simp only [SV.ren, Shape.ren, List.map_cons, List.map_nil, V.list.injEq, List.cons.injEq,
        and_true] at eb
      simp only [SV.ren, Shape.ren] at ea
      simp only [rens, List.map_cons, List.map_nil, SV.ren, ea, eb, apply, opListWith]
      exact ⟨_, rfl, by simp only [Ren, SV.ren, Shape.ren, List.map_append, List.map_cons, List.map_nil]⟩
    · trivial
  · trivial

theorem headO_ren {G σ} : Follows G σ headO (apply .head) := by
  intro _ ps
  unfold headO
  split
  · simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opList, List.head?_map]
    exact orFaultO_ren
  · trivial

theorem tailO_ren {G σ} : Follows G σ tailO (apply .tail) := by
  intro _ ps
  unfold tailO
  split
  · rfl
  · exact ⟨_, rfl, rfl⟩
  · trivial

theorem nth_map {α β} (f : α → β) : ∀ (xs : List α) (i : Nat), nth (xs.map f) i = (nth xs i).map f := by
  intro xs i
  rw [nth_getO, nth_getO, List.getElem?_map]

theorem atO_ren {G σ} : Follows G σ atO (apply .at) := by
  intro _ ps
  unfold atO
  split
  · simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, ren_int, apply, opListWith, opAt,
      nth_map]
    split
    · rfl
    · exact orFaultO_ren
  · trivial

theorem projO_ren {G σ} (j : Nat) : Follows G σ (projO j) (apply (.proj j)) := by
  intro _ ps
  unfold projO
  split
  · rename_i rows t vs
    simp only [rens, List.map_cons, List.map_nil, SV.ren, Shape.ren, apply, opProj, ← args_ren, nth_map]
    cases nth (shaped (rowOf rows t) vs) j with
    | none => trivial
    | some p => exact ⟨_, rfl, rfl⟩
  · trivial

/-- **Every operator with an answer respects the renaming.** -/
theorem applyO_ren {G σ} (o : Op) : Follows G σ (applyO G o) (apply o) := by
  intro i ps
  unfold applyO
  split
  · rename_i h
    rw [plains_ren h]
    cases e : apply o (ps.map (·.2)) with
    | ok v => exact ok_plain
    | fault => rfl
    | gap g => trivial
  · cases o <;> first
      | exact eqO_ren false i ps
      | exact eqO_ren true i ps
      | exact union_ren i ps
      | exact inter_ren i ps
      | exact diff_ren i ps
      | exact subset_ren i ps
      | exact memO_ren i ps
      | exact lenO_ren i ps
      | exact isEmptyO_ren i ps
      | exact concatO_ren i ps
      | exact pushO_ren i ps
      | exact headO_ren i ps
      | exact tailO_ren i ps
      | exact atO_ren i ps
      | exact getO_ren i ps
      | exact hasKeyO_ren i ps
      | exact removeO_ren i ps
      | exact putO_ren i ps
      | exact keysO_ren i ps
      | exact projO_ren _ i ps
      | trivial

end F0.V11
