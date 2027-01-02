import SymEval

/-!
# Soundness of the symbolic evaluator

`sev_ok` and `sev_fault` have one premise: the assignment satisfies the cube. They follow the
recursion of `interp`, one lemma for each combinator. `eval_mono` says that more fuel changes no
result except a gap. It moves a guard's truth to the fuel at which an invariant is asked for.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

variable {c : Cube} {ρ : Nat → V}

theorem bad_bind {α β} {w} {k : α → Res β} : (bad w : Res α).bind k = bad w := rfl

theorem truth_sound {s b} (sat : c.Sat ρ) (h : Sv.truth c s = .ok b) : s.inst ρ = .bool b := by
  unfold Sv.truth at h
  split at h
  · rename_i e; cases h; exact known_sound sat e
  · cases h
  · unfold undecided at h; split at h <;> cases h

theorem truth_fault {s} (h : Sv.truth c s = .fault) : False := by
  unfold Sv.truth at h
  split at h
  · cases h
  · cases h
  · unfold undecided at h; split at h <;> cases h

theorem insts_append {xs ys} : insts ρ (xs ++ ys) = insts ρ xs ++ insts ρ ys := by
  simp only [insts_map, List.map_append]

theorem insts_length {xs} : (insts ρ xs).length = xs.length := by simp [insts_map]

theorem insts_nth {xs i} : nth (insts ρ xs) i = (nth xs i).map (Sv.inst ρ) := by
  rw [insts_map, nth_map]

theorem gen_agrees {o ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply o (insts ρ ss)) (gen c o ss) := by
  unfold gen
  split
  · rename_i vs e
    rw [knowns_sound sat e]
    cases apply o vs <;> first | rfl | trivial
  · exact undecided_agrees

/-! ## Sets of known elements -/

theorem pickOf_mem {α} {x : α} : ∀ {bs xs}, x ∈ pickOf bs xs → x ∈ xs
  | [], [], h | [], _ :: _, h | _ :: _, [], h => by cases h
  | b :: bs, y :: xs, h => by
    simp only [pickOf] at h
    split at h
    · exact (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (pickOf_mem h)
    · exact List.mem_cons_of_mem _ (pickOf_mem h)

theorem pickOf_ascending : ∀ {bs xs}, Ascending xs → Ascending (pickOf bs xs)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => trivial
  | b :: bs, x :: xs, ⟨h, k⟩ => by
    simp only [pickOf]
    split
    · exact ⟨fun w m => h w (pickOf_mem m), pickOf_ascending k⟩
    · exact pickOf_ascending k

theorem ascends_sound : ∀ {vs}, ascends vs = true → Ascending vs
  | [], _ => trivial
  | [_], _ => ⟨by simp, trivial⟩
  | a :: b :: vs, h => by
    unfold ascends at h
    split at h
    · rename_i lt
      have rest := ascends_sound h
      refine ⟨fun w m => ?_, rest⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · exact cmp_trans lt (rest.1 w m)
    · cases h

theorem now_inst {g : Bit} (sat : c.Sat ρ) : (g.now c).inst ρ = g.inst ρ := by
  unfold Bit.now
  split
  · rename_i e; exact (bit_known sat e).symm
  · rfl

theorem pickOf_all {α β} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
    pickOf (xs.map fun _ => true) ys = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: xs, y :: ys, h => by simp only [List.map_cons, pickOf, ite_true, pickOf_all (xs := xs) (ys := ys) (by simpa using h)]

theorem bits_sound {s gs us} (sat : c.Sat ρ) (h : Sv.bits c s = some (gs, us)) :
    s.inst ρ = .list (pickOf (gs.map (Bit.inst ρ)) us) := by
  rw [← head_inst sat]
  unfold Sv.bits at h
  split at h
  · rename_i e
    split at h <;> cases h
    rename_i k
    rw [e, Sv.inst, knowns_sound sat k, List.map_map]
    congr 2
    exact List.map_congr_left fun g _ => (now_inst sat).symm
  · split at h <;> cases h
    rename_i e
    rw [known_sound sat e, List.map_map]
    exact congrArg V.list (pickOf_all rfl).symm

/-- What a set is, by its bits. -/
theorem bitOf_sound {u} : ∀ {gs us}, Ascending us →
    (u ∈ pickOf (gs.map (Bit.inst ρ)) us ↔ (bitOf u gs us).inst ρ = true)
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [pickOf, bitOf, Bit.inst]
  | g :: gs, w :: us, ⟨h, k⟩ => by
    have rest := bitOf_sound (u := u) (gs := gs) k
    simp only [List.map_cons, pickOf, bitOf]
    by_cases e : u = w
    · subst e
      have out : u ∉ pickOf (gs.map (Bit.inst ρ)) us := fun m => by
        have := h u (pickOf_mem m)
        rw [cmp_refl] at this; cases this
      rw [ite_eq_left (same_iff.mpr rfl)]
      cases g.inst ρ <;> simp [out]
    · have : u.same w = false := by
        cases l : u.same w
        · rfl
        · exact absurd (same_iff.mp l) e
      rw [this]
      simp only [Bool.false_eq_true, ite_false]
      rw [← rest]
      cases g.inst ρ <;> simp [e]

theorem setOf_sound {s gs us} (sat : c.Sat ρ) (h : Sv.setOf c s = some (gs, us)) :
    s.inst ρ = .list (pickOf (gs.map (Bit.inst ρ)) us) ∧ Ascending us := by
  unfold Sv.setOf at h
  split at h <;> try contradiction
  rename_i e
  split at h <;> cases h
  rename_i asc
  exact ⟨bits_sound sat e, ascends_sound asc⟩

theorem covering_sound {us ws vs} (h : covering us ws = some vs) :
    (vs = us ∨ vs = ws) ∧ (∀ v ∈ us, v ∈ vs) ∧ ∀ v ∈ ws, v ∈ vs := by
  unfold covering at h
  split at h
  · rename_i all
    cases h
    exact ⟨.inl rfl, fun _ m => m, fun v m => mem_iff.mp (List.all_eq_true.mp all v m)⟩
  · split at h <;> cases h
    rename_i all
    exact ⟨.inr rfl, fun v m => mem_iff.mp (List.all_eq_true.mp all v m), fun _ m => m⟩

theorem undecided_never {α} {ss} {a : α} : undecided c ss ≠ .ok a := by
  unfold undecided; split <;> nofun

theorem undecided_fault {α} {ss} : (undecided c ss : Sx α) ≠ .fault := by
  unfold undecided; split <;> nofun

theorem ask_never {α} {g : Bit} {a : α} : g.ask c ≠ .ok a := by
  unfold Bit.ask; split <;> nofun

theorem ask_fault {α} {g : Bit} : (g.ask c : Sx α) ≠ .fault := by
  unfold Bit.ask; split <;> nofun

theorem ask_agrees {α β} {f : α → β} {r} {g : Bit} : Agrees f r (g.ask c) := by
  unfold Bit.ask; split <;> trivial

theorem bitsBy_sound {f : V → Sx Bit} {g : V → Bool} (h : ∀ u b, f u = .ok b → b.inst ρ = g u) :
    ∀ {us bs}, bitsBy f us = .ok bs → bs.map (Bit.inst ρ) = us.map g
  | [], _, e => by cases e; rfl
  | u :: us, _, e => by
    unfold bitsBy at e
    cases k : f u with
    | ok b =>
      rw [k] at e
      cases k' : bitsBy f us with
      | ok bs =>
        rw [k'] at e
        cases e
        simp only [List.map_cons, h u b k, bitsBy_sound h k']
      | _ => rw [k'] at e; cases e
    | _ => rw [k] at e; cases e

theorem bitsBy_fault {f : V → Sx Bit} (h : ∀ u, f u ≠ .fault) : ∀ {us}, bitsBy f us ≠ .fault
  | [], e => by cases e
  | u :: us, e => by
    unfold bitsBy at e
    cases k : f u with
    | ok b =>
      rw [k] at e
      cases k' : bitsBy f us with
      | fault => exact bitsBy_fault h k'
      | _ => rw [k'] at e; cases e
    | fault => exact h u k
    | need => rw [k] at e; cases e

theorem pickOf_filter {g : V → Bool} : ∀ {us}, pickOf (us.map g) us = us.filter g
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, pickOf, List.filter, pickOf_filter (us := us)]
    cases g u <;> rfl

/-- An operator that decides each element by itself. `f` does that on bits and `g` on Booleans. -/
theorem bitwise_agrees {o f} {g : Bool → Bool → Bool} {op : List V → List V → List V} {ss} (sat : c.Sat ρ)
    (none_ : g false false = false)
    (is_ : ∀ xs ys, apply o [.list xs, .list ys] = .ok (.list (op xs ys)))
    (asc : ∀ {xs ys}, Ascending xs → Ascending ys → Ascending (op xs ys))
    (has : ∀ {xs ys v}, v ∈ op xs ys ↔ g (mem v xs) (mem v ys) = true)
    (bits : ∀ a b r, f a b = .ok r → r.inst ρ = g (a.inst ρ) (b.inst ρ))
    (total : ∀ a b, f a b ≠ .fault) :
    Agrees (Sv.inst ρ) (apply o (insts ρ ss)) (bitwise c o f ss) := by
  unfold bitwise
  split
  · rename_i a b
    split
    · rename_i gs us hs ws _ ha hb
      obtain ⟨ea, ua⟩ := setOf_sound sat ha
      obtain ⟨eb, ub⟩ := setOf_sound sat hb
      split
      · rename_i vs cov
        obtain ⟨one, fa, fb⟩ := covering_sound cov
        have uv : Ascending vs := by rcases one with rfl | rfl <;> assumption
        cases k : bitsBy (fun u => f (bitOf u gs us) (bitOf u hs ws)) vs with
        | ok bs =>
          have same := bitsBy_sound (ρ := ρ)
            (g := fun u => g ((bitOf u gs us).inst ρ) ((bitOf u hs ws).inst ρ))
            (fun u b e => bits _ _ _ e) k
          simp only [Sx.bind, Agrees, insts, ea, eb, is_, Sv.inst, insts_val, same, pickOf_filter]
          refine congrArg (fun l => Res.ok (V.list l)) (ascending_ext (asc (pickOf_ascending ua) (pickOf_ascending ub))
            (ascending_filter _ uv) fun v => ?_)
          have ma : mem v (pickOf (gs.map (Bit.inst ρ)) us) = (bitOf v gs us).inst ρ :=
            bool_ext (mem_iff.trans (bitOf_sound ua))
          have mb : mem v (pickOf (hs.map (Bit.inst ρ)) ws) = (bitOf v hs ws).inst ρ :=
            bool_ext (mem_iff.trans (bitOf_sound ub))
          rw [has, List.mem_filter, ma, mb]
          constructor
          · intro t
            refine ⟨?_, t⟩
            cases x : (bitOf v gs us).inst ρ with
            | true => exact fa v (pickOf_mem ((bitOf_sound ua).mpr x))
            | false => cases y : (bitOf v hs ws).inst ρ with
              | true => exact fb v (pickOf_mem ((bitOf_sound ub).mpr y))
              | false => rw [x, y, none_] at t; cases t
          · exact fun t => t.2
        | fault => exact absurd k (bitsBy_fault fun u => total _ _)
        | need => trivial
      · exact gen_agrees sat
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem or_sound {a b r : Bit} (h : a.or c b = .ok r) : r.inst ρ = (a.inst ρ || b.inst ρ) := by
  unfold Bit.or at h
  split at h
  · cases h; rfl
  · cases h; simp [Bit.inst]
  · cases h; rfl
  · cases h; simp [Bit.inst]
  · split at h
    · rename_i e; cases h; cases Nat.eq_of_beq_eq_true e; simp
    · exact absurd h undecided_never
  all_goals exact absurd h ask_never

theorem butNot_sound {a b r : Bit} (h : a.butNot c b = .ok r) : r.inst ρ = (a.inst ρ && !b.inst ρ) := by
  unfold Bit.butNot at h
  split at h
  · cases h; rfl
  · cases h; simp [Bit.inst]
  · cases h; simp [Bit.inst]
  · exact absurd h undecided_never
  · split at h
    · rename_i e; cases h; cases Nat.eq_of_beq_eq_true e; simp [Bit.inst]
    · exact absurd h undecided_never
  all_goals exact absurd h ask_never

theorem or_total {a b : Bit} : a.or c b ≠ .fault := by
  unfold Bit.or
  split <;> first
    | exact ask_fault
    | (intro h; cases h; done)
    | (split <;> first | exact undecided_fault | (intro h; cases h))

theorem butNot_total {a b : Bit} : a.butNot c b ≠ .fault := by
  unfold Bit.butNot
  split <;> first
    | exact undecided_fault
    | exact ask_fault
    | (intro h; cases h; done)
    | (split <;> first | exact undecided_fault | (intro h; cases h))

theorem union_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .union (insts ρ ss)) (bitwise c .union (Bit.or c) ss) :=
  bitwise_agrees (g := fun a b => a || b) (op := fun xs ys => toSet (xs ++ ys)) sat rfl (fun _ _ => rfl)
    (fun _ _ => toSet_ascending _) (by simp [mem_toSet, mem_iff]) (fun _ _ _ => or_sound) fun _ _ => or_total

theorem diff_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .diff (insts ρ ss)) (bitwise c .diff (Bit.butNot c) ss) :=
  bitwise_agrees (g := fun a b => a && !b) (op := fun xs ys => xs.filter fun x => !mem x ys) sat rfl (fun _ _ => rfl)
    (fun h _ => ascending_filter _ h) (by simp [List.mem_filter, mem_iff]) (fun _ _ _ => butNot_sound)
    fun _ _ => butNot_total

/-! ## Equality -/

/-- A decided answer to `p`. A question of this kind never faults. -/
def Tells (p : Prop) : Sx Bool → Prop
  | .ok b => b = true ↔ p
  | .fault => False
  | .need _ => True

theorem undecided_tells {p ss} : Tells p (undecided c ss) := by
  unfold undecided; split <;> trivial

theorem ask_tells {p} {g : Bit} : Tells p (g.ask c) := by
  unfold Bit.ask; split <;> trivial

theorem le_tells {a b} (sat : c.Sat ρ) : Tells (a.eval ρ ≤ b.eval ρ) (c.le a b) := by
  have h := le_agrees (a := a) (b := b) sat
  cases e : c.le a b with
  | ok x => rw [e] at h; rw [← ile_iff, Res.ok.inj h]; exact Iff.rfl
  | fault => rw [e] at h; cases h
  | need => trivial

theorem Tells.bind {p q : Prop} {r : Sx Bool} {k : Bool → Sx Bool} (h : Tells p r)
    (yes : p → Tells q (k true)) (no : ¬ p → Tells q (k false)) : Tells q (r.bind k) := by
  cases r with
  | ok b =>
    cases b with
    | true => exact yes (h.mp rfl)
    | false => exact no fun hp => by cases h.mpr hp
  | fault => exact h.elim
  | need => trivial

theorem sameForm_tells {a b} (sat : c.Sat ρ) : Tells (a.inst ρ = b.inst ρ) (c.sameForm a b) := by
  unfold Cube.sameForm
  split
  · rename_i x y ha hb
    rw [form_sound sat ha, form_sound sat hb]
    refine (le_tells sat).bind (fun l => ?_) (fun l => ?_)
    · have g := le_tells (a := y) (b := x) sat
      cases e : c.le y x with
      | ok r =>
        rw [e] at g
        simp only [Tells, V.int.injEq] at g ⊢
        rw [g]; omega
      | fault => rw [e] at g; exact g
      | need => trivial
    · simp only [Tells, V.int.injEq, Bool.false_eq_true, false_iff]; omega
  · exact undecided_tells

theorem cellIs_tells {i w} (sat : c.Sat ρ) : Tells (ρ i = w) (c.cellIs i w) := by
  unfold Cube.cellIs
  split
  · rename_i vs e
    split
    · trivial
    · rename_i h
      simp only [Tells, Bool.false_eq_true, false_iff]
      intro k
      exact h (mem_iff.mpr (k ▸ sat.1 i _ e))
  · exact sameForm_tells (a := .cell i) (b := .val w) sat

theorem zipSame_tells {f : Sv → Sv → Sx Bool} (h : ∀ a b, Tells (a.inst ρ = b.inst ρ) (f a b)) :
    ∀ {as bs}, Tells (insts ρ as = insts ρ bs) (zipSame f as bs)
  | [], [] => by simp [zipSame, Tells]
  | [], _ :: _ => by simp [zipSame, Tells, insts]
  | _ :: _, [] => by simp [zipSame, Tells, insts]
  | a :: as, b :: bs => by
    have one := h a b
    have rest := zipSame_tells h (as := as) (bs := bs)
    unfold zipSame
    simp only [insts, List.cons.injEq]
    split
    · rename_i e
      rw [e] at one
      have one := one.mp rfl
      cases k : zipSame f as bs <;> rw [k] at rest <;> simp_all [Tells]
    · rename_i e
      rw [e] at one
      simp only [Tells, Bool.false_eq_true, false_iff] at one ⊢
      exact fun k => one k.1
    · trivial
    · split
      · rename_i k
        rw [k] at rest
        simp only [Tells, Bool.false_eq_true, false_iff] at rest ⊢
        exact fun k => rest k.2
      · trivial

theorem bitEq_tells {a b : Bit} : Tells (a.inst ρ = b.inst ρ) (a.eq c b) := by
  unfold Bit.eq
  split
  · rename_i a b; cases a <;> cases b <;> simp [Tells, Bit.inst]
  · split
    · rename_i e; cases Nat.eq_of_beq_eq_true e; simp [Tells]
    · exact undecided_tells
  · exact undecided_tells
  · exact undecided_tells
  · exact ask_tells
  · exact ask_tells

theorem allBits_tells {f : V → Sx Bool} {p : V → Prop} (h : ∀ u, Tells (p u) (f u)) :
    ∀ {us}, Tells (∀ u ∈ us, p u) (allBits f us)
  | [] => by simp [allBits, Tells]
  | u :: us => by
    have one := h u
    have rest := allBits_tells h (us := us)
    unfold allBits
    simp only [List.forall_mem_cons]
    split
    · rename_i e
      rw [e] at one
      have one := one.mp rfl
      cases k : allBits f us <;> rw [k] at rest <;> simp_all [Tells]
    · rename_i e
      rw [e] at one
      simp only [Tells, Bool.false_eq_true, false_iff] at one ⊢
      exact fun k => one k.1
    · trivial
    · split
      · rename_i k
        rw [k] at rest
        simp only [Tells, Bool.false_eq_true, false_iff] at rest ⊢
        exact fun k => rest k.2
      · trivial

theorem sameSet_tells {a b} (sat : c.Sat ρ) : Tells (a.inst ρ = b.inst ρ) (c.sameSet a b) := by
  unfold Cube.sameSet
  split
  · split
    · rename_i gs us hs ws ha hb
      obtain ⟨ea, ua⟩ := setOf_sound sat ha
      obtain ⟨eb, ub⟩ := setOf_sound sat hb
      split
      · rename_i vs cov
        obtain ⟨_, fa, fb⟩ := covering_sound cov
        have h := allBits_tells (p := fun u => (bitOf u gs us).inst ρ = (bitOf u hs ws).inst ρ)
          (fun u => bitEq_tells (c := c)) (us := vs)
        have same : (∀ u ∈ vs, (bitOf u gs us).inst ρ = (bitOf u hs ws).inst ρ) ↔ a.inst ρ = b.inst ρ := by
          rw [ea, eb, V.list.injEq]
          constructor
          · intro all
            refine ascending_ext (pickOf_ascending ua) (pickOf_ascending ub) fun v => ?_
            constructor
            · exact fun m => (bitOf_sound ub).mpr (all v (fa v (pickOf_mem m)) ▸ (bitOf_sound ua).mp m)
            · exact fun m => (bitOf_sound ua).mpr ((all v (fb v (pickOf_mem m))).symm ▸ (bitOf_sound ub).mp m)
          · intro e u _
            exact bool_ext ((bitOf_sound ua).symm.trans ((by rw [e] : _ ↔ _).trans (bitOf_sound ub)))
        rwa [same] at h
      · exact undecided_tells
    · exact undecided_tells
  · exact sameForm_tells sat

theorem sameBits_sound (sat : c.Sat ρ) : ∀ {gs hs}, sameBits c gs hs = true →
    gs.map (Bit.inst ρ) = hs.map (Bit.inst ρ)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | g :: gs, b :: bs, h => by
    unfold sameBits at h
    split at h
    · rename_i eq
      rw [eq, List.map_cons, List.map_cons, sameBits_sound sat h]
    split at h <;> try contradiction
    rename_i e
    have t := bitEq_tells (ρ := ρ) (c := c) (a := g.now c) (b := b.now c)
    rw [e, now_inst sat, now_inst sat] at t
    rw [List.map_cons, List.map_cons, t.mp rfl, sameBits_sound sat h]

theorem sameSlots_sound {f : Sv → Sv → Sx Bool} (sat : c.Sat ρ)
    (one : ∀ a b, Tells (a.inst ρ = b.inst ρ) (f a b)) {a b}
    (h : sameSlots c f a b = true) : a.inst ρ = b.inst ρ := by
  unfold sameSlots at h
  split at h <;> try contradiction
  rename_i gs xs hs ys
  simp only [Bool.and_eq_true] at h
  obtain ⟨bits, vals⟩ := h
  have t := zipSame_tells one (as := xs) (bs := ys)
  split at vals <;> try contradiction
  rename_i e
  rw [e] at t
  rw [Sv.inst, Sv.inst, sameBits_sound sat bits, t.mp rfl]

theorem same_tells (sat : c.Sat ρ) : ∀ {n a b}, Tells (a.inst ρ = b.inst ρ) (c.same n a b)
  | 0, _, _ => trivial
  | n + 1, a, b => by
    rw [← head_inst (s := a) sat, ← head_inst (s := b) sat]
    unfold Cube.same
    generalize a.head c = x, b.head c = y
    split
    · exact same_iff
    · exact cellIs_tells sat
    · simp only [Sv.inst]
      rw [eq_comm]; exact cellIs_tells sat
    · split
      · rename_i h
        cases Nat.eq_of_beq_eq_true h
        simp [Tells]
      · exact sameForm_tells sat
    · split
      · rename_i ha hb
        rw [fields_sound sat ha, fields_sound sat hb]
        split
        · rename_i h
          cases Nat.eq_of_beq_eq_true h
          simp only [V.con.injEq, true_and]
          exact zipSame_tells fun a b => same_tells sat
        · rename_i h
          simp only [Tells, V.con.injEq, Bool.false_eq_true, false_iff]
          exact fun k => h (by simp [k.1])
      · split
        · rename_i ha hb
          rw [elems_sound sat ha, elems_sound sat hb]
          simp only [V.list.injEq]
          exact zipSame_tells fun a b => same_tells sat
        · split
          · rename_i e
            exact ⟨fun _ => sameSlots_sound sat (fun a b => same_tells sat) e, fun _ => rfl⟩
          · exact sameSet_tells sat

theorem same_agrees (sat : c.Sat ρ) {n a b} :
    Agrees id (.ok ((a.inst ρ).same (b.inst ρ))) (c.same n a b) := by
  have h := same_tells (n := n) (a := a) (b := b) sat
  cases e : c.same n a b with
  | ok x => rw [e] at h; exact congrArg Res.ok (bool_ext (by rw [same_iff]; exact h.symm))
  | fault => rw [e] at h; exact h.elim
  | need => trivial

/-! ## Operators -/

/-- A result that the canonical side already has as a value. -/
theorem Agrees.map {α β β'} {f : α → β} {g : Sv → β'} {b : β} {s : Sx α} {k : β → β'} {k' : α → Sv}
    (h : Agrees f (.ok b) s) (hk : ∀ a, k (f a) = g (k' a)) :
    Agrees g (.ok (k b)) (s.bind fun a => .ok (k' a)) :=
  Agrees.bind (r := .ok b) (k := fun b => .ok (k b)) h fun a => congrArg Res.ok (hk a)

theorem not_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .not (insts ρ ss)) (sNot c ss) := by
  unfold sNot
  split
  · rename_i a
    cases e : a.truth c with
    | ok b => simp only [insts, truth_sound sat e]; rfl
    | fault => exact (truth_fault e).elim
    | need => trivial
  · exact gen_agrees sat

theorem eq_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .eq (insts ρ ss)) (sEq c ss) := by
  unfold sEq
  split
  · exact (same_agrees sat).map (k := V.bool) fun _ => rfl
  · exact gen_agrees sat

theorem ne_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .ne (insts ρ ss)) (sNe c ss) := by
  unfold sNe
  split
  · exact (same_agrees sat).map (k := fun b => V.bool !b) fun _ => rfl
  · exact gen_agrees sat

theorem times_sound {a b z} (h : times a b = some z) : z.eval ρ = a.eval ρ * b.eval ρ := by
  unfold times at h
  split at h
  · rename_i e; cases h; rw [scale_eval]; simp [Atom.eval, e, tsum]
  · rename_i e _
    cases h
    rw [scale_eval, Int.mul_comm, show b.eval ρ = b.k by simp [Atom.eval, e, tsum]]
  · cases h

theorem linear_sound {o a b z s w} (h : linear o a b = some z) :
    arith o s w (a.eval ρ) (b.eval ρ) = fit s w (z.eval ρ) := by
  unfold linear at h
  split at h
  · cases h; simp only [arith, raw, add_eval]
  · cases h; simp only [arith, raw, sub_eval]
  · simp only [arith, raw, times_sound h]
  · cases h

theorem isQuot_sound {x z : Atom} {d} (sat : c.Sat ρ) (h : c.isQuot x d z = true) :
    d * z.eval ρ ≤ x.eval ρ ∧ x.eval ρ ≤ d * z.eval ρ + (d - 1) := by
  simp only [Cube.isQuot, Bool.and_eq_true] at h
  have lo := entails_sound sat h.1
  have hi := entails_sound sat h.2
  simp only [Atom.Holds, sub_eval, add_eval, scale_eval, const_eval] at lo hi
  omega

theorem quot_sound {x z : Atom} {d} (sat : c.Sat ρ) (h : c.quot x d = some (.ok z)) :
    d * z.eval ρ ≤ x.eval ρ ∧ x.eval ρ ≤ d * z.eval ρ + (d - 1) := by
  unfold Cube.quot at h
  split at h
  · split at h
    · rename_i k; cases h; exact isQuot_sound sat k
    · split at h <;> cases h
      rename_i k; exact isQuot_sound sat k
  · split at h
    · rename_i k; cases h; exact isQuot_sound sat k
    · split at h <;> cases h

theorem quot_total {x : Atom} {d} : c.quot x d ≠ some .fault := by
  unfold Cube.quot
  repeat' split
  all_goals nofun

/-- Above zero, rounding toward zero is rounding down, and such bounds leave one quotient. -/
theorem quot_value {x z d : Int} (pos : 1 ≤ d) (sign : 0 ≤ x) (lo : d * z ≤ x) (hi : x ≤ d * z + (d - 1)) :
    x.tdiv d = z ∧ x.tmod d = x - d * z := by
  have := (Int.ediv_emod_unique (a := x) (b := d) (q := z) (r := x - d * z) (by omega)).mpr
    ⟨by omega, by omega, by omega⟩
  rw [Int.tdiv_eq_ediv_of_nonneg sign, Int.tmod_eq_emod_of_nonneg sign]
  exact this

theorem divide_agrees {o s w other} {x z : Atom} {d : Int} (sat : c.Sat ρ) (pos : 1 ≤ d)
    (div : (x.eval ρ).tdiv d = z.eval ρ) (mod : (x.eval ρ).tmod d = x.eval ρ - d * z.eval ρ)
    (rest : Agrees (Sv.inst ρ) (arith o s w (x.eval ρ) d) other) :
    Agrees (Sv.inst ρ) (arith o s w (x.eval ρ) d) (sDivide c o s w x z d other) := by
  have nonzero : isZero d = false := by
    cases h : isZero d with
    | false => rfl
    | true => have := isZero_iff.mp h; omega
  have left : (x.sub (z.scale d)).eval ρ = x.eval ρ - d * z.eval ρ := by rw [sub_eval, scale_eval]
  unfold sDivide
  split
  · simp only [arith, nonzero, div, Bool.false_eq_true, ite_false]
    exact fit_agrees sat
  · simp only [arith, nonzero, div, mod, Bool.false_eq_true, ite_false, ← left]
    exact (fit_agrees sat).bind fun _ => fit_agrees sat
  · simp only [arith, nonzero, mod, Bool.false_eq_true, ite_false, ← left]
    exact fit_agrees sat
  · exact rest

theorem sQuot_agrees {o s w other} {x y : Atom} (sat : c.Sat ρ)
    (rest : Agrees (Sv.inst ρ) (arith o s w (x.eval ρ) (y.eval ρ)) other) :
    Agrees (Sv.inst ρ) (arith o s w (x.eval ρ) (y.eval ρ)) (sQuot c o s w x y other) := by
  unfold sQuot
  split <;> try exact rest
  rename_i none_ _
  split <;> try exact rest
  rename_i pos
  have value : y.eval ρ = y.k := by simp only [Atom.eval, none_, tsum]; omega
  rw [value] at rest ⊢
  split <;> try exact rest
  rename_i r found
  have sign := le_agrees (a := .const 0) (b := x) sat
  rw [const_eval] at sign
  cases k : c.le (.const 0) x with
  | fault => rw [k] at sign; cases sign
  | need => trivial
  | ok b =>
    cases b with
    | false =>
      rw [k] at sign
      injection sign with sign
      have neg : ¬ 0 ≤ x.eval ρ := fun h => by rw [ile_iff.mpr h] at sign; cases sign
      split <;> try exact rest
      rename_i magnitude hm
      cases magnitude with
      | need => trivial
      | fault => exact absurd hm quot_total
      | ok q =>
        obtain ⟨lo, hi⟩ := quot_sound sat hm
        simp only [scale_eval, Int.neg_one_mul] at lo hi
        obtain ⟨div, _⟩ := quot_value (ile_iff.mp pos) (by omega) lo hi
        rw [Int.neg_tdiv] at div
        have trunc : (x.eval ρ).tdiv y.k = (q.scale (-1)).eval ρ := by
          rw [scale_eval, Int.neg_one_mul]
          omega
        exact divide_agrees sat (ile_iff.mp pos) trunc (by rw [Int.tmod_def, trunc]) rest
    | true =>
      rw [k] at sign
      injection sign with sign
      cases r with
      | need => trivial
      | fault => exact absurd found quot_total
      | ok z =>
        obtain ⟨lo, hi⟩ := quot_sound sat found
        obtain ⟨div, mod⟩ := quot_value (ile_iff.mp pos) (ile_iff.mp sign) lo hi
        exact divide_agrees sat (ile_iff.mp pos) div mod rest

theorem arith_agrees {o s w ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.arith o s w) (insts ρ ss)) (sArith c o s w ss) := by
  unfold sArith
  split
  · split
    · rename_i a b _ _ _ _ ha hb
      split
      · rename_i h
        simp only [insts, form_sound sat ha, form_sound sat hb, apply, opInts, linear_sound h]
        exact fit_agrees sat
      · have rest := gen_agrees (o := .arith o s w) (ss := [a, b]) sat
        simp only [insts, form_sound sat ha, form_sound sat hb, apply, opInts] at rest ⊢
        exact sQuot_agrees sat rest
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem linear_raw {o a b z} (h : linear o a b = some z) :
    raw o (a.eval ρ) (b.eval ρ) = z.eval ρ := by
  unfold linear at h
  split at h
  · cases h; simp only [raw, add_eval]
  · cases h; simp only [raw, sub_eval]
  · simp only [raw, times_sound h]
  · cases h

theorem bits_agrees {s w} {z q : Atom} (sat : c.Sat ρ)
    (bounds : Int.ofNat (2 ^ w) * q.eval ρ ≤ z.eval ρ ∧
      z.eval ρ ≤ Int.ofNat (2 ^ w) * q.eval ρ + (Int.ofNat (2 ^ w) - 1)) :
    Agrees (Sv.inst ρ) (.ok (wrap s w (z.eval ρ))) (sBits c s w z q) := by
  let m := Int.ofNat (2 ^ w)
  let r := z.sub (q.scale m)
  have pos : 0 < m := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  change m * q.eval ρ ≤ z.eval ρ ∧ z.eval ρ ≤ m * q.eval ρ + (m - 1) at bounds
  have mod : z.eval ρ % m = r.eval ρ := by
    simp only [r, sub_eval, scale_eval]
    exact ((Int.ediv_emod_unique (a := z.eval ρ) (b := m) (q := q.eval ρ)
      (r := z.eval ρ - m * q.eval ρ) pos).mpr ⟨by omega, by omega, by omega⟩).2
  dsimp only [wrap, sBits]
  rw [mod]
  cases s with
  | false => simp [Agrees, term_inst, r, m]
  | true =>
    have sign := le_agrees (a := .const (Int.ofNat (2 ^ (w - 1)))) (b := r) sat
    rw [const_eval] at sign
    simp only [Bool.true_and, ↓reduceIte]
    refine sign.map (k := fun high => V.int (if high then r.eval ρ - m else r.eval ρ)) ?_
    intro high
    cases high <;> simp [term_inst, sub_eval, const_eval, r, m]

theorem wrap_agrees {s w other} {z : Atom} (sat : c.Sat ρ)
    (rest : Agrees (Sv.inst ρ) (.ok (wrap s w (z.eval ρ))) other) :
    Agrees (Sv.inst ρ) (.ok (wrap s w (z.eval ρ))) (sWrap c s w z other) := by
  dsimp only [sWrap]
  split
  · rename_i h; exact bits_agrees sat (isQuot_sound sat h)
  split
  · rename_i h; exact bits_agrees sat (isQuot_sound sat h)
  split <;> try trivial
  split
  · exact rest
  · rename_i qs e
    cases qs with
    | fault => exact absurd e quot_total
    | need => trivial
    | ok q => exact bits_agrees sat (quot_sound sat e)

theorem wrapping_agrees {o s w ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.wrapping o s w) (insts ρ ss)) (sWrapping c o s w ss) := by
  unfold sWrapping
  split
  · split
    · rename_i a b _ _ _ _ ha hb
      split
      · rename_i h
        have rest := gen_agrees (o := .wrapping o s w) (ss := [a, b]) sat
        simp only [insts, form_sound sat ha, form_sound sat hb, apply, opInts, linear_raw h] at rest ⊢
        exact wrap_agrees sat rest
      · exact gen_agrees sat
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem clamp_agrees {s w} {z : Atom} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (.ok (clamp s w (z.eval ρ))) (sClamp c s w z) := by
  have lo := lt_agrees (a := z) (b := .const (lowest s w)) sat
  have hi := lt_agrees (a := .const (highest s w)) (b := z) sat
  rw [const_eval] at lo hi
  unfold sClamp clamp
  cases p : c.lt z (.const (lowest s w)) with
  | fault => rw [p] at lo; cases lo
  | need => trivial
  | ok x =>
    rw [p] at lo
    have lo : ilt (z.eval ρ) (lowest s w) = x := Res.ok.inj lo
    cases x with
    | true => simp [Sx.bind, lo, Agrees, Sv.inst]
    | false =>
      cases q : c.lt (.const (highest s w)) z with
      | fault => rw [q] at hi; cases hi
      | need => trivial
      | ok y =>
        rw [q] at hi
        have hi : ilt (highest s w) (z.eval ρ) = y := Res.ok.inj hi
        cases y <;> simp [Sx.bind, lo, hi, Agrees, Sv.inst, term_inst]

theorem saturating_agrees {o s w ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.saturating o s w) (insts ρ ss)) (sSaturating c o s w ss) := by
  unfold sSaturating
  split
  · split
    · rename_i ha hb
      split
      · rename_i h
        simp only [insts, form_sound sat ha, form_sound sat hb, apply, opInts, linear_raw h]
        exact clamp_agrees sat
      · exact gen_agrees sat
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem neg_agrees {s w ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.neg s w) (insts ρ ss)) (sNeg c s w ss) := by
  unfold sNeg
  split
  · split
    · rename_i x ha
      have h := fit_agrees (s := s) (w := w) (a := x.scale (-1)) sat
      rw [scale_eval, Int.neg_one_mul] at h
      simpa only [insts, form_sound sat ha, apply, opInt] using h
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem cast_agrees {s w ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.cast s w) (insts ρ ss)) (sCast c s w ss) := by
  unfold sCast
  split
  · split
    · rename_i ha
      simp only [insts, form_sound sat ha, apply, opInt]
      exact fit_agrees sat
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem rel_agrees {o ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.rel o) (insts ρ ss)) (sRel c o ss) := by
  unfold sRel
  split
  · split
    · rename_i x y ha hb
      simp only [insts, form_sound sat ha, form_sound sat hb, apply, opInts]
      refine Agrees.map (f := id) (k := V.bool) ?_ fun _ => rfl
      cases o
      · exact lt_agrees sat
      · exact le_agrees sat
      · exact lt_agrees sat
      · exact le_agrees sat
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem fit_value {s w a r} (h : F0.V11.fit s w a = .ok r) : r = .int a := by
  unfold F0.V11.fit at h
  split at h <;> cases h
  rfl

theorem total_agrees (sat : c.Sat ρ) : ∀ {ss acc},
    Agrees (Sv.inst ρ) (total.go (acc.eval ρ) (insts ρ ss)) (sTotal c acc ss)
  | [], acc => congrArg Res.ok term_inst.symm
  | s :: ss, acc => by
    unfold sTotal
    split
    · rename_i x e
      have one := fit_agrees (s := true) (w := 64) (a := acc.add x) sat
      have rest := total_agrees sat (ss := ss) (acc := acc.add x)
      rw [add_eval] at one rest
      simp only [insts, form_sound sat e, total.go]
      cases k : c.fit true 64 (acc.add x) with
      | ok r =>
        rw [k] at one
        have one : F0.V11.fit true 64 (acc.eval ρ + x.eval ρ) = _ := one
        have v := fit_value one
        rw [one, v]
        exact rest
      | fault => rw [k] at one; rw [show F0.V11.fit true 64 _ = _ from one]; exact rfl
      | need => trivial
    · exact undecided_agrees

theorem sum_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .sum (insts ρ ss)) (sSum c ss) := by
  unfold sSum
  split
  · split
    · rename_i e; simp only [insts, elems_sound sat e]; exact rfl
    · rename_i xs some e
      simp only [insts, elems_sound sat e, apply, opList]
      have h := total_agrees (ss := xs) (acc := .const 0) sat
      rw [const_eval] at h
      cases xs with
      | nil => exact absurd rfl some
      | cons => exact h
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem bit_sv {g : Bit} (sat : c.Sat ρ) (h : g.boolean c = true) : g.sv.inst ρ = .bool (g.inst ρ) := by
  cases g with
  | lit => rfl
  | cell i =>
    simp only [Bit.boolean] at h
    simp only [Bit.sv, Sv.inst, Bit.inst]
    split at h
    · rename_i vs e
      have := List.all_eq_true.mp h _ (sat.1 i _ e)
      cases k : ρ i <;> simp_all [aBool, isYes]
    · rename_i e
      rw [show ρ i = _ from sat.1 i _ e]; rfl
    · cases h
  | any => cases h

theorem countBits_sound (sat : c.Sat ρ) : ∀ {gs xs n}, countBits c gs xs = some n →
    Int.ofNat (pickOf (gs.map (Bit.inst ρ)) (insts ρ xs)).length = n.eval ρ
  | [], _, _, h => by unfold countBits at h; cases h; rw [const_eval]; rfl
  | _ :: _, [], _, h => by unfold countBits at h; cases h; rw [const_eval]; rfl
  | g :: gs, x :: xs, _, h => by
    unfold countBits at h
    split at h <;> try contradiction
    rename_i a e
    have rest := countBits_sound sat e
    simp only [Int.ofNat_eq_natCast] at rest
    have one := now_inst (g := g) sat
    simp only [List.map_cons, insts, pickOf, ← one, Int.ofNat_eq_natCast]
    split at h
    · rename_i k; cases h
      simp only [k, Bit.inst, ite_true, List.length_cons, add_eval, const_eval]; omega
    · rename_i k; cases h
      simpa only [k, Bit.inst, Bool.false_eq_true, ite_false] using rest
    · rename_i i k
      split at h <;> cases h
      rename_i b
      have v := bit_sv sat b
      simp only [Bit.sv, Sv.inst] at v
      rw [k, add_eval]
      simp only [Atom.eval, tsum, v]
      simp only [Atom.eval] at rest
      cases Bit.inst ρ (.cell i) <;> simp [num] <;> omega
    · cases h

theorem anyThere_sound (sat : c.Sat ρ) : ∀ {gs xs}, anyThere c gs xs = true →
    pickOf (gs.map (Bit.inst ρ)) (insts ρ xs) ≠ []
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | g :: gs, x :: xs, h => by
    simp only [anyThere, Bool.or_eq_true] at h
    simp only [List.map_cons, insts, pickOf]
    rcases h with h | h
    · split at h
      · rename_i k; rw [bit_known sat k]; simp
      · cases h
    · have := anyThere_sound sat h
      split
      · simp
      · exact this

theorem len_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .len (insts ρ ss)) (sLen c ss) := by
  unfold sLen
  split
  · split
    · rename_i e
      simp only [insts, elems_sound sat e, apply, opList, insts_length]; exact rfl
    · split
      · rename_i e
        split
        · rename_i n k
          simp only [insts, apply, opList, Agrees, term_inst]
          rw [← head_inst sat, e, Sv.inst]
          simp only [countBits_sound sat k]
        · exact gen_agrees sat
      · exact gen_agrees sat
  · exact gen_agrees sat

theorem isEmpty_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .isEmpty (insts ρ ss)) (sIsEmpty c ss) := by
  unfold sIsEmpty
  split
  · split
    · rename_i xs e
      simp only [insts, elems_sound sat e, apply, opList]
      cases xs <;> exact rfl
    · split
      · rename_i gs ys e
        split
        · rename_i k
          simp only [insts, apply, opList, Agrees]
          rw [← head_inst sat, e, Sv.inst]
          have := anyThere_sound sat k
          cases l : pickOf (gs.map (Bit.inst ρ)) (insts ρ ys) with
          | nil => exact absurd l this
          | cons => rfl
        · split
          · rename_i n k
            have lt := le_tells (a := n) (b := .const 0) sat
            have len := countBits_sound sat k
            split
            · rename_i b h
              rw [h] at lt
              simp only [Tells, const_eval] at lt
              simp only [insts, apply, opList, Agrees]
              rw [← head_inst sat, e, Sv.inst]
              have eq : (pickOf (gs.map (Bit.inst ρ)) (insts ρ ys)).isEmpty = b := by
                cases l : pickOf (gs.map (Bit.inst ρ)) (insts ρ ys) with
                | nil =>
                  rw [l] at len
                  simp only [List.length_nil, Int.ofNat_eq_natCast] at len
                  have : n.eval ρ ≤ 0 := by omega
                  exact (lt.mpr this).symm
                | cons _ _ =>
                  rw [l] at len
                  simp only [List.length_cons, Int.ofNat_eq_natCast] at len
                  have : ¬ n.eval ρ ≤ 0 := by omega
                  cases b with
                  | true => exact absurd (lt.mp rfl) this
                  | false => rfl
              dsimp only
              rw [eq]; rfl
            · exact gen_agrees sat
          · exact gen_agrees sat
      · exact gen_agrees sat
  · exact gen_agrees sat

theorem mem_cons {v w : V} {ws} : (mem v (w :: ws) = true) ↔ (v = w ∨ mem v ws = true) := by
  simp [mem_iff]

theorem anySame_tells {x} {f : Sv → Sx Bool} (h : ∀ s, Tells (x = s.inst ρ) (f s)) :
    ∀ {ss}, Tells (mem x (insts ρ ss) = true) (anySame f ss)
  | [] => by simp [anySame, Tells, insts, mem]
  | s :: ss => by
    have one := h s
    have rest := anySame_tells h (ss := ss)
    unfold anySame
    simp only [insts, mem_cons]
    split
    · rename_i e
      rw [e] at one
      simp only [Tells, true_iff]
      exact .inl (one.mp rfl)
    · rename_i e
      rw [e] at one
      have ne : ¬ x = s.inst ρ := fun k => by cases one.mpr k
      cases k : anySame f ss <;> rw [k] at rest <;> simp_all [Tells]
    · trivial
    · split
      · rename_i k
        rw [k] at rest
        simp only [Tells, true_iff]
        exact .inr (rest.mp rfl)
      · trivial

theorem memberOf_sound {x a s : Sv} (sat : c.Sat ρ) (h : x.memberOf c a = some s) :
    ∃ vs, a.inst ρ = .list vs ∧ s.inst ρ = .bool (mem (x.inst ρ) vs) := by
  unfold Sv.memberOf at h
  split at h
  · rename_i i e
    split at h
    · rename_i vs k
      refine ⟨vs, known_sound sat k, ?_⟩
      rw [member_sound sat h, ← head_inst (s := x) sat, e]; rfl
    · cases h
  · cases h

theorem mem_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .mem (insts ρ ss)) (sMem c ss) := by
  unfold sMem
  split
  · rename_i x a
    split
    · rename_i s e
      obtain ⟨vs, ea, es⟩ := memberOf_sound sat e
      simp only [insts, ea, apply, opTwo, Agrees, es]
    split
    · rename_i xs e
      simp only [insts, elems_sound sat e, apply, opTwo]
      refine Agrees.map (f := id) (k := V.bool) ?_ fun _ => rfl
      have h := anySame_tells (x := x.inst ρ) (ss := xs)
        fun s => same_tells (n := sameDepth) (a := x) (b := s) sat
      cases k : anySame (c.same sameDepth x) xs with
      | ok b => rw [k] at h; exact congrArg Res.ok (bool_ext h.symm)
      | fault => rw [k] at h; exact h.elim
      | need => trivial
    · simp only [memberBit_eq]
      cases hx : x.known c with
      | none => exact gen_agrees sat
      | some u =>
        cases ha : a.setOf c with
        | none => exact gen_agrees sat
        | some pair =>
          obtain ⟨gs, us⟩ := pair
          obtain ⟨ea, ua⟩ := setOf_sound sat ha
          simp only [Option.bind_some, Option.map_some]
          split
          · exact ask_agrees
          · rename_i b _ eq
            cases eq
            split
            · rename_i ok
              simp only [insts, known_sound sat hx, ea, apply, opTwo, Agrees, bit_sv sat ok]
              exact congrArg (fun b => Res.ok (V.bool b)) (bool_ext (mem_iff.trans (bitOf_sound ua)))
            · exact gen_agrees sat
          · contradiction
  · exact gen_agrees sat

/-! ### Elements that may be there -/

/-- The elements that are there. -/
def there (ρ : Nat → V) : List Item → List V
  | [] => []
  | x :: xs => if x.1.inst ρ then x.2.inst ρ :: there ρ xs else there ρ xs

theorem there_append : ∀ {xs ys}, there ρ (xs ++ ys) = there ρ xs ++ there ρ ys
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [List.cons_append, there, there_append (xs := xs)]
    split <;> rfl

theorem there_with {g : Bit} : ∀ {ss : List Sv}, there ρ (ss.map fun s => (g, s)) =
    if g.inst ρ then insts ρ ss else []
  | [] => by simp [there, insts]
  | s :: ss => by
    simp only [List.map_cons, there, there_with (ss := ss)]
    cases g.inst ρ <;> rfl

theorem there_zip : ∀ {gs : List Bit} {xs : List Sv}, there ρ (gs.zip xs) =
    pickOf (gs.map (Bit.inst ρ)) (insts ρ xs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | g :: gs, x :: xs => by simp only [List.zip_cons_cons, there, List.map_cons, insts, pickOf, there_zip]

theorem items_sound {s xs} (sat : c.Sat ρ) (h : Sv.items c s = some xs) : s.inst ρ = .list (there ρ xs) := by
  unfold Sv.items at h
  split at h
  · rename_i e; cases h
    rw [elems_sound sat e, there_with]; rfl
  · split at h <;> cases h
    rename_i gs ys e
    rw [← head_inst sat, e, there_zip, Sv.inst, List.map_map]
    congr 2
    exact List.map_congr_left fun g _ => (now_inst sat).symm

theorem zip_unzip {α β} : ∀ {xs : List (α × β)}, (xs.map (·.1)).zip (xs.map (·.2)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.zip_cons_cons, zip_unzip (xs := xs)]

theorem itemsSv_inst {xs : List Item} : (itemsSv xs).inst ρ = .list (there ρ xs) := by
  unfold itemsSv
  split
  · rename_i all
    simp only [Sv.inst, V.list.injEq]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at all
      have yes : x.1.inst ρ = true := by
        have := all.1
        split at this
        · rename_i e; rw [e]; rfl
        · cases this
      simp only [List.map_cons, insts, there, yes, ite_true, ih all.2]
  · simp only [Sv.inst, V.list.injEq]
    rw [← there_zip]
    congr 1
    exact zip_unzip

theorem withoutItems_agrees {ys} (sat : c.Sat ρ) : ∀ {xs},
    Agrees (there ρ) (.ok ((there ρ xs).filter fun v => !mem v (insts ρ ys))) (withoutItems c ys xs)
  | [] => rfl
  | x :: xs => by
    have h := anySame_tells (x := x.2.inst ρ) (ss := ys)
      fun s => same_tells (n := sameDepth) (a := x.2) (b := s) sat
    unfold withoutItems
    cases k : anySame (c.same sameDepth x.2) ys with
    | need => trivial
    | fault => rw [k] at h; exact h.elim
    | ok remove =>
      rw [k] at h
      have m : mem (x.2.inst ρ) (insts ρ ys) = remove := bool_ext h.symm
      have rest := withoutItems_agrees (ys := ys) (xs := xs) sat
      cases e : withoutItems c ys xs with
      | need => trivial
      | fault => rw [e] at rest; cases rest
      | ok zs =>
        rw [e] at rest
        have r := Res.ok.inj rest
        cases remove <;> cases g : x.1.inst ρ <;>
          simp only [Sx.bind, Agrees, there, g, Bool.false_eq_true, ↓reduceIte, List.filter_cons, m, r] <;> rfl

theorem sDiff_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .diff (insts ρ ss)) (sDiff c ss) := by
  unfold sDiff
  split
  · split
    · rename_i hy hx
      simp only [insts, items_sound sat hx, elems_sound sat hy, apply, opLists]
      exact Agrees.map (k := V.list) (withoutItems_agrees sat) fun _ => itemsSv_inst.symm
    · exact diff_agrees sat
  · exact diff_agrees sat

private theorem cell_bool_num {i} (sat : c.Sat ρ) (h : (Bit.cell i).boolean c = true) :
    num (ρ i) = if Bit.inst ρ (.cell i) then 1 else 0 := by
  have v := bit_sv sat h
  simp only [Bit.sv, Sv.inst] at v
  rw [v]
  cases Bit.inst ρ (.cell i) <;> rfl

theorem and_sound (sat : c.Sat ρ) {a b r : Bit} (h : a.and c b = .ok r) :
    r.inst ρ = (a.inst ρ && b.inst ρ) := by
  unfold Bit.and at h
  split at h
  · cases h; rfl
  · cases h; simp [Bit.inst]
  · cases h; rfl
  · cases h; simp [Bit.inst]
  · rename_i i j
    split at h
    · rename_i e; cases h; cases Nat.eq_of_beq_eq_true e; simp
    · split at h
      · rename_i bs
        simp only [Bool.and_eq_true] at bs
        have hi := cell_bool_num sat bs.1
        have hj := cell_bool_num sat bs.2
        have le := le_tells (a := Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (b := .const 1) sat
        cases k : c.le (Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (.const 1) with
        | need => rw [k] at h; cases h
        | fault => rw [k] at le; exact le.elim
        | ok x =>
          rw [k] at h le
          simp only [Tells] at le
          rw [add_eval, const_eval] at le
          simp only [Atom.eval, tsum, hi, hj] at le
          cases x with
          | true =>
            cases h
            have le := le.mp rfl
            cases ha : Bit.inst ρ (.cell i) <;> cases hb : Bit.inst ρ (.cell j)
            · rfl
            · rfl
            · rfl
            · rw [ha, hb] at le; exact absurd le (by decide)
          | false =>
            cases h
            cases ha : Bit.inst ρ (.cell i) <;> cases hb : Bit.inst ρ (.cell j)
            · rw [ha, hb] at le; exact absurd (le.mpr (by decide)) (by decide)
            · rw [ha, hb] at le; exact absurd (le.mpr (by decide)) (by decide)
            · rw [ha, hb] at le; exact absurd (le.mpr (by decide)) (by decide)
            · rfl
      · exact absurd h undecided_never
  all_goals exact absurd h ask_never

theorem and_total (sat : c.Sat ρ) {a b : Bit} : a.and c b ≠ .fault := by
  unfold Bit.and
  split
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rename_i i j
    split
    · intro h; cases h
    · split
      · have le := le_tells (a := Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (b := .const 1) sat
        cases k : c.le (Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (.const 1) with
        | ok x => cases x <;> intro h <;> cases h
        | fault => rw [k] at le; exact le.elim
        | need => intro h; cases h
      · exact undecided_fault
  all_goals exact ask_fault

theorem withinItems_agrees {ys} (sat : c.Sat ρ) : ∀ {xs},
    Agrees (there ρ) (.ok ((there ρ xs).filter fun v => mem v (insts ρ ys))) (withinItems c ys xs)
  | [] => rfl
  | x :: xs => by
    have h := anySame_tells (x := x.2.inst ρ) (ss := ys)
      fun s => same_tells (n := sameDepth) (a := x.2) (b := s) sat
    unfold withinItems
    cases k : anySame (c.same sameDepth x.2) ys with
    | need => trivial
    | fault => rw [k] at h; exact h.elim
    | ok keep =>
      rw [k] at h
      have m : mem (x.2.inst ρ) (insts ρ ys) = keep := bool_ext h.symm
      have rest := withinItems_agrees (ys := ys) (xs := xs) sat
      cases e : withinItems c ys xs with
      | need => trivial
      | fault => rw [e] at rest; cases rest
      | ok zs =>
        rw [e] at rest
        have r := Res.ok.inj rest
        cases keep <;> cases g : x.1.inst ρ <;>
          simp only [Sx.bind, Agrees, there, g, Bool.false_eq_true, ↓reduceIte, List.filter_cons, m, r] <;> rfl

theorem sInter_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .inter (insts ρ ss)) (sInter c ss) := by
  unfold sInter
  split
  · rename_i a b
    split
    · rename_i gs us hs ws _ ha hb
      obtain ⟨ea, ua⟩ := setOf_sound sat ha
      obtain ⟨eb, ub⟩ := setOf_sound sat hb
      let vs := us.filter (mem · ws)
      have uv : Ascending vs := ascending_filter _ ua
      change Agrees (Sv.inst ρ) (apply .inter (insts ρ [a, b]))
        ((bitsBy (fun u => (bitOf u gs us).and c (bitOf u hs ws)) vs).bind fun bs =>
          .ok (.pick bs (vs.map .val)))
      cases k : bitsBy (fun u => (bitOf u gs us).and c (bitOf u hs ws)) vs with
      | ok bs =>
        have same := bitsBy_sound (ρ := ρ)
          (g := fun u => (bitOf u gs us).inst ρ && (bitOf u hs ws).inst ρ)
          (fun u b e => and_sound sat e) k
        simp only [Sx.bind, Agrees, insts, ea, eb, apply, opLists, Sv.inst, insts_val, same, pickOf_filter]
        refine congrArg (fun l => Res.ok (V.list l)) (ascending_ext (ascending_filter _ (pickOf_ascending ua))
          (ascending_filter _ uv) fun v => ?_)
        have mb : mem v (pickOf (hs.map (Bit.inst ρ)) ws) = (bitOf v hs ws).inst ρ :=
          bool_ext (mem_iff.trans (bitOf_sound ub))
        simp only [List.mem_filter, mem_iff, mb, vs, Bool.and_eq_true]
        constructor
        · rintro ⟨ha', hb'⟩
          exact ⟨⟨pickOf_mem ha', pickOf_mem ((bitOf_sound ub).mpr hb')⟩, (bitOf_sound ua).mp ha', hb'⟩
        · exact fun h => ⟨(bitOf_sound ua).mpr h.2.1, h.2.2⟩
      | fault => exact absurd k (bitsBy_fault fun u => and_total sat)
      | need => trivial
    · split
      · rename_i hy hx
        simp only [insts, items_sound sat hx, elems_sound sat hy, apply, opLists]
        exact Agrees.map (k := V.list) (withinItems_agrees sat) fun _ => itemsSv_inst.symm
      · exact gen_agrees sat
  · exact gen_agrees sat

theorem disjoint_tells (sat : c.Sat ρ) {a b : Bit} :
    Tells (!(a.inst ρ && b.inst ρ) = true) (a.disjoint c b) := by
  unfold Bit.disjoint
  split
  · simp [Tells, Bit.inst]
  · simp [Tells, Bit.inst]
  · simp [Tells, Bit.inst]
  · exact undecided_tells
  · exact undecided_tells
  · rename_i i j
    split
    · exact undecided_tells
    · split
      · rename_i bs
        simp only [Bool.and_eq_true] at bs
        have hi := cell_bool_num sat bs.1
        have hj := cell_bool_num sat bs.2
        have le := le_tells (a := Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (b := .const 1) sat
        cases k : c.le (Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (.const 1) with
        | need => trivial
        | fault => rw [k] at le; exact le.elim
        | ok x =>
          rw [k] at le
          simp only [Tells] at le ⊢
          rw [add_eval, const_eval] at le
          simp only [Atom.eval, tsum, hi, hj] at le
          rw [le]
          cases ha : Bit.inst ρ (.cell i) <;> cases hb : Bit.inst ρ (.cell j) <;> simp
      · exact undecided_tells
  · exact ask_tells
  · exact ask_tells

theorem bitLe_tells (sat : c.Sat ρ) {a b : Bit} :
    Tells (a.inst ρ = true → b.inst ρ = true) (a.le c b) := by
  unfold Bit.le
  split
  · simp [Tells, Bit.inst]
  · simp [Tells, Bit.inst]
  · simp [Tells, Bit.inst]
  · exact undecided_tells
  · exact undecided_tells
  · rename_i i j
    split
    · rename_i e; cases Nat.eq_of_beq_eq_true e; simp [Tells]
    · split
      · rename_i bs
        simp only [Bool.and_eq_true] at bs
        have hi := cell_bool_num sat bs.1
        have hj := cell_bool_num sat bs.2
        have le := le_tells (a := ⟨0, [(1, i)]⟩) (b := ⟨0, [(1, j)]⟩) sat
        cases k : c.le ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩ with
        | need => trivial
        | fault => rw [k] at le; exact le.elim
        | ok x =>
          rw [k] at le
          simp only [Tells, Atom.eval, tsum, hi, hj] at le ⊢
          rw [le]
          cases ha : Bit.inst ρ (.cell i) <;> cases hb : Bit.inst ρ (.cell j) <;> simp
      · exact undecided_tells
  · exact ask_tells
  · exact ask_tells

theorem allItems_tells {f : Item → Sx Bool} {p : Item → Prop} (h : ∀ x, Tells (p x) (f x)) :
    ∀ {xs}, Tells (∀ x ∈ xs, p x) (allItems f xs)
  | [] => by simp [allItems, Tells]
  | x :: xs => by
    have one := h x
    have rest := allItems_tells h (xs := xs)
    unfold allItems
    simp only [List.forall_mem_cons]
    split
    · rename_i e
      rw [e] at one
      have one := one.mp rfl
      cases k : allItems f xs <;> rw [k] at rest <;> simp_all [Tells]
    · rename_i e
      rw [e] at one
      simp only [Tells, Bool.false_eq_true, false_iff] at one ⊢
      exact fun k => one k.1
    · trivial
    · split
      · rename_i k
        rw [k] at rest
        simp only [Tells, Bool.false_eq_true, false_iff] at rest ⊢
        exact fun k => rest k.2
      · trivial

theorem itemIn_tells {ys} (sat : c.Sat ρ) (x : Item) :
    Tells (x.1.inst ρ = true → mem (x.2.inst ρ) (insts ρ ys) = true) (itemIn c ys x) := by
  have h := anySame_tells (x := x.2.inst ρ) (ss := ys)
    fun s => same_tells (n := sameDepth) (a := x.2) (b := s) sat
  unfold itemIn
  split
  · rename_i k; simp [Tells, bit_known sat k]
  · rename_i k
    have hg := bit_known sat k
    cases e : anySame (c.same sameDepth x.2) ys <;> rw [e] at h <;> simp_all [Tells]
  · split
    · rename_i e; rw [e] at h; simp [Tells, h.mp rfl]
    · exact ask_tells

theorem itemDisjoint_tells {ys} (sat : c.Sat ρ) (x : Item) :
    Tells (x.1.inst ρ = true → mem (x.2.inst ρ) (insts ρ ys) = false) (itemDisjoint c ys x) := by
  have h := anySame_tells (x := x.2.inst ρ) (ss := ys)
    fun s => same_tells (n := sameDepth) (a := x.2) (b := s) sat
  unfold itemDisjoint
  split
  · rename_i k; simp [Tells, bit_known sat k]
  · rename_i k
    have hg := bit_known sat k
    cases e : anySame (c.same sameDepth x.2) ys with
    | ok b => rw [e] at h; cases b <;> simp_all [Sx.bind, Tells]
    | fault => rw [e] at h; exact h.elim
    | need => trivial
  · split
    · rename_i e; rw [e] at h
      have hf : mem (x.2.inst ρ) (insts ρ ys) = false := by
        cases m : mem (x.2.inst ρ) (insts ρ ys) with
        | false => rfl
        | true => cases h.mpr m
      simp [Tells, hf]
    · exact ask_tells

theorem there_mem {xs : List Item} {v : V} : v ∈ there ρ xs ↔ ∃ x ∈ xs, x.1.inst ρ = true ∧ x.2.inst ρ = v := by
  induction xs with
  | nil => simp [there]
  | cons x xs ih =>
    simp only [there, List.mem_cons]
    cases g : x.1.inst ρ with
    | true =>
      simp only [ite_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨y, hy, hg, hv⟩)
        · exact ⟨x, .inl rfl, g, rfl⟩
        · exact ⟨y, .inr hy, hg, hv⟩
      · rintro ⟨y, rfl | hy, hg, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨y, hy, hg, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨y, hy, hg, hv⟩; exact ⟨y, .inr hy, hg, hv⟩
      · rintro ⟨y, rfl | hy, hg, hv⟩
        · rw [g] at hg; cases hg
        · exact ⟨y, hy, hg, hv⟩

theorem disjoint_agrees {a b} (sat : c.Sat ρ) :
    Agrees id (match a.inst ρ, b.inst ρ with
      | .list xs, .list ys => .ok (xs.filter (mem · ys)).isEmpty
      | _, _ => bad "operand shape") (sDisjoint c a b) := by
  unfold sDisjoint
  cases ha : a.setOf c with
  | some p =>
    obtain ⟨gs, us⟩ := p
    cases hb : b.setOf c with
    | some q =>
      obtain ⟨hs, ws⟩ := q
      obtain ⟨ea, ua⟩ := setOf_sound sat ha
      obtain ⟨eb, ub⟩ := setOf_sound sat hb
      have h := allBits_tells (p := fun u => !((bitOf u gs us).inst ρ && (bitOf u hs ws).inst ρ) = true)
        (fun u => disjoint_tells sat) (us := us.filter (mem · ws))
      have eq : (∀ u ∈ us.filter (mem · ws), !((bitOf u gs us).inst ρ && (bitOf u hs ws).inst ρ) = true) ↔
          ((pickOf (gs.map (Bit.inst ρ)) us).filter (mem · (pickOf (hs.map (Bit.inst ρ)) ws))).isEmpty = true := by
        rw [List.isEmpty_iff, List.filter_eq_nil_iff]
        constructor
        · intro all v mv mb
          have h1 := (bitOf_sound ua).mp mv
          have h2 := (bitOf_sound ub).mp (mem_iff.mp mb)
          have hmem : v ∈ us.filter (mem · ws) :=
            List.mem_filter.mpr ⟨pickOf_mem mv, mem_iff.mpr (pickOf_mem (mem_iff.mp mb))⟩
          have bad := all v hmem
          simp [h1, h2] at bad
        · intro empty u hu
          obtain ⟨_, _⟩ := List.mem_filter.mp hu
          cases ha' : (bitOf u gs us).inst ρ with
          | false => rfl
          | true =>
            cases hb' : (bitOf u hs ws).inst ρ with
            | false => rfl
            | true =>
              exact absurd (mem_iff.mpr ((bitOf_sound ub).mpr hb')) (empty u ((bitOf_sound ua).mpr ha'))
      rw [ea, eb]
      simp only
      cases e : allBits (fun u => (bitOf u gs us).disjoint c (bitOf u hs ws)) (us.filter (mem · ws)) with
      | ok r => rw [e] at h; simp only [Agrees, id]; exact congrArg Res.ok (bool_ext (eq.symm.trans h.symm))
      | fault => rw [e] at h; exact h.elim
      | need => trivial
    | none =>
      simp only
      cases hy : b.elems c with
      | some ys =>
        cases hx : a.items c with
        | some xs =>
          have h := allItems_tells (itemDisjoint_tells (ys := ys) sat) (xs := xs)
          have eq : (∀ x ∈ xs, x.1.inst ρ = true → mem (x.2.inst ρ) (insts ρ ys) = false) ↔
              ((there ρ xs).filter (mem · (insts ρ ys))).isEmpty = true := by
            rw [List.isEmpty_iff, List.filter_eq_nil_iff]
            constructor
            · intro all v mv
              obtain ⟨x, hx', hg, rfl⟩ := there_mem.mp mv
              simp [all x hx' hg]
            · intro empty x hx' hg
              cases m : mem (x.2.inst ρ) (insts ρ ys) with
              | false => rfl
              | true => exact absurd m (empty _ (there_mem.mpr ⟨x, hx', hg, rfl⟩))
          rw [items_sound sat hx, elems_sound sat hy]
          simp only
          cases e : allItems (itemDisjoint c ys) xs with
          | ok r => rw [e] at h; simp only [Agrees, id]; exact congrArg Res.ok (bool_ext (eq.symm.trans h.symm))
          | fault => rw [e] at h; exact h.elim
          | need => trivial
        | none => exact undecided_agrees
      | none => exact undecided_agrees
  | none =>
    simp only
    cases hy : b.elems c with
    | some ys =>
      cases hx : a.items c with
      | some xs =>
        have h := allItems_tells (itemDisjoint_tells (ys := ys) sat) (xs := xs)
        have eq : (∀ x ∈ xs, x.1.inst ρ = true → mem (x.2.inst ρ) (insts ρ ys) = false) ↔
            ((there ρ xs).filter (mem · (insts ρ ys))).isEmpty = true := by
          rw [List.isEmpty_iff, List.filter_eq_nil_iff]
          constructor
          · intro all v mv
            obtain ⟨x, hx', hg, rfl⟩ := there_mem.mp mv
            simp [all x hx' hg]
          · intro empty x hx' hg
            cases m : mem (x.2.inst ρ) (insts ρ ys) with
            | false => rfl
            | true => exact absurd m (empty _ (there_mem.mpr ⟨x, hx', hg, rfl⟩))
        rw [items_sound sat hx, elems_sound sat hy]
        simp only
        cases e : allItems (itemDisjoint c ys) xs with
        | ok r => rw [e] at h; simp only [Agrees, id]; exact congrArg Res.ok (bool_ext (eq.symm.trans h.symm))
        | fault => rw [e] at h; exact h.elim
        | need => trivial
      | none => exact undecided_agrees
    | none => exact undecided_agrees

theorem subset_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .subset (insts ρ ss)) (sSubset c ss) := by
  unfold sSubset
  split
  · rename_i a b
    split
    · rename_i gs us hs ws _ ha hb
      obtain ⟨ea, ua⟩ := setOf_sound sat ha
      obtain ⟨eb, ub⟩ := setOf_sound sat hb
      have h := allBits_tells (p := fun u => (bitOf u gs us).inst ρ = true → (bitOf u hs ws).inst ρ = true)
        (fun u => bitLe_tells sat) (us := us)
      have eq : (∀ u ∈ us, (bitOf u gs us).inst ρ = true → (bitOf u hs ws).inst ρ = true) ↔
          (pickOf (gs.map (Bit.inst ρ)) us).all (mem · (pickOf (hs.map (Bit.inst ρ)) ws)) = true := by
        rw [List.all_eq_true]
        constructor
        · intro all v mv
          exact mem_iff.mpr ((bitOf_sound ub).mpr (all v (pickOf_mem mv) ((bitOf_sound ua).mp mv)))
        · intro all u _ ha'
          exact (bitOf_sound ub).mp (mem_iff.mp (all u ((bitOf_sound ua).mpr ha')))
      simp only [insts, ea, eb, apply, opLists]
      cases e : allBits (fun u => (bitOf u gs us).le c (bitOf u hs ws)) us with
      | ok r => rw [e] at h; simp only [Sx.bind, Agrees, bool]
                exact congrArg (fun x => Res.ok (V.bool x)) (bool_ext (eq.symm.trans h.symm))
      | fault => rw [e] at h; exact h.elim
      | need => trivial
    · split
      · rename_i ys xs hy hx
        have h := allItems_tells (itemIn_tells (ys := ys) sat) (xs := xs)
        have eq : (∀ x ∈ xs, x.1.inst ρ = true → mem (x.2.inst ρ) (insts ρ ys) = true) ↔
            (there ρ xs).all (mem · (insts ρ ys)) = true := by
          rw [List.all_eq_true]
          constructor
          · intro all v mv
            obtain ⟨x, hx, hg, rfl⟩ := there_mem.mp mv
            exact all x hx hg
          · intro all x hx hg
            exact all _ (there_mem.mpr ⟨x, hx, hg, rfl⟩)
        simp only [insts, items_sound sat hx, elems_sound sat hy, apply, opLists]
        cases e : allItems (itemIn c ys) xs with
        | ok r => rw [e] at h; simp only [Sx.bind, Agrees, bool, Sv.inst]
                  exact congrArg (fun x => Res.ok (V.bool x)) (bool_ext (eq.symm.trans h.symm))
        | fault => rw [e] at h; exact h.elim
        | need => trivial
      · exact gen_agrees sat
  · exact gen_agrees sat

theorem range_sound {s vs} (sat : c.Sat ρ) (h : Sv.range c s = some vs) : s.inst ρ ∈ vs := by
  unfold Sv.range at h
  split at h
  · rename_i e; cases h; exact List.mem_singleton.mpr (known_sound sat e)
  · split at h <;> try contradiction
    rename_i i e
    split at h <;> cases h
    rename_i k
    rw [← head_inst sat, e]
    exact sat.1 i _ k

theorem ranges_sound (sat : c.Sat ρ) : ∀ {xs vs}, ranges c xs = some vs → ∀ v ∈ there ρ xs, v ∈ vs
  | [], _, _, _, m => by cases m
  | x :: xs, _, h, v, m => by
    unfold ranges at h
    split at h <;> cases h
    rename_i us vs e k
    have rest := ranges_sound sat k v
    refine List.mem_append.mpr ?_
    simp only [there] at m
    split at m
    · rcases List.mem_cons.mp m with rfl | m
      · exact .inl (range_sound sat e)
      · exact .inr (rest m)
    · exact .inr (rest m)

theorem mem_one {u v} : mem v [u] = u.same v :=
  bool_ext (by simp only [mem_iff, List.mem_singleton, same_iff]; exact eq_comm)

theorem itemIs_sound {u x b} (sat : c.Sat ρ) (h : itemIs c u x = .ok b) :
    b.inst ρ = (x.1.inst ρ && u.same (x.2.inst ρ)) := by
  obtain ⟨g, s⟩ := x
  unfold itemIs at h
  dsimp only at h ⊢
  split at h
  · cases h; rfl
  · split at h
    · rename_i v e
      cases h
      rw [known_sound sat e]
      cases u.same v <;> simp [Bit.inst]
    · split at h <;> try contradiction
      rename_i i e
      rw [← head_inst (s := s) sat, e]
      split at h <;> try contradiction
      rename_i vs k
      split at h
      · split at h
        · rename_i n l _
          cases h
          simp only [Bit.inst, Sv.inst, markOf_sound sat l, mem_one, isYes, Bool.true_and]
        · cases h
        · exact absurd h ask_never
      · rename_i out
        cases h
        have : u.same (ρ i) = false := Bool.eq_false_iff.mpr fun e =>
          out (same_iff.mp e ▸ mem_iff.mpr (sat.1 i _ k))
        simp only [Bit.inst, Sv.inst, this, Bool.and_false]

theorem itemIs_total {u x} : itemIs c u x ≠ .fault := by
  unfold itemIs
  repeat' split
  all_goals first | exact ask_fault | nofun

theorem cells_inst {g : Bit} (h : ∀ b, g ≠ .lit b) : (g.cells.any fun i => isYes (ρ i)) = g.inst ρ := by
  cases g with
  | lit b => exact absurd rfl (h b)
  | cell i => simp [Bit.cells, Bit.inst]
  | any => rfl

theorem join_inst {g h : Bit} : (g.join h).inst ρ = (g.inst ρ || h.inst ρ) := by
  unfold Bit.join
  split
  · rfl
  · simp [Bit.inst]
  · rfl
  · simp [Bit.inst]
  · rename_i a b _ _
    have ha : ∀ x, g ≠ .lit x := fun x e => by cases x <;> simp_all
    have hb : ∀ x, h ≠ .lit x := fun x e => by cases x <;> simp_all
    rw [Bit.inst, List.any_append, cells_inst ha, cells_inst hb]

theorem someIs_sound {u} (sat : c.Sat ρ) : ∀ {xs b}, someIs c u xs = .ok b → b.inst ρ = mem u (there ρ xs)
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    unfold someIs at h
    cases e : itemIs c u x with
    | ok a =>
      rw [e] at h
      cases k : someIs c u xs with
      | ok b =>
        rw [k] at h
        cases h
        rw [join_inst, itemIs_sound sat e, someIs_sound sat k, there]
        cases x.1.inst ρ with
        | false => simp
        | true =>
          refine bool_ext ?_
          simp only [Bool.true_and, ite_true, mem_cons, Bool.or_eq_true, same_iff]
      | _ => rw [k] at h; cases h
    | _ => rw [e] at h; cases h

theorem someIs_total {u} : ∀ {xs}, someIs c u xs ≠ .fault
  | [], h => by cases h
  | x :: xs, h => by
    unfold someIs at h
    cases e : itemIs c u x with
    | ok a =>
      rw [e] at h
      cases k : someIs c u xs with
      | fault => exact someIs_total k
      | _ => rw [k] at h; cases h
    | fault => exact itemIs_total e
    | need => rw [e] at h; cases h

theorem toSet_same {xs} (h : Ascending xs) : toSet xs = xs :=
  ascending_ext (toSet_ascending _) h fun _ => mem_toSet

theorem Agrees.decided {α} {s : Sx α} {a : α} (h : Agrees id (.ok a) s) :
    s = .ok a ∨ ∃ w, s = .need w := by
  cases s with
  | need w => exact .inr ⟨w, rfl⟩
  | fault => cases h
  | ok b => exact .inl (congrArg Sx.ok (Res.ok.inj h).symm)

theorem intOrder_agrees {s t} (sat : c.Sat ρ) :
    Agrees id (.ok (V.cmp (s.inst ρ) (t.inst ρ))) (intOrder c s t) := by
  unfold intOrder
  split
  · rename_i x y hx hy
    have lt := lt_agrees (a := x) (b := y) sat
    have le := le_agrees (a := x) (b := y) sat
    have compare : V.cmp (s.inst ρ) (t.inst ρ) = icmp (x.eval ρ) (y.eval ρ) := by
      rw [form_sound sat hx, form_sound sat hy]; rfl
    rcases lt.decided with h | ⟨_, h⟩ <;> rw [h] <;> try trivial
    simp only [compare, Sx.bind, ilt]
    cases cmp : icmp (x.eval ρ) (y.eval ρ)
    · rfl
    all_goals
      rcases le.decided with k | ⟨_, k⟩ <;> rw [k] <;> try trivial
      simp only [ile, cmp]
      rfl
  · exact undecided_agrees

theorem orderFields_agrees {cmp : Sv → Sv → Sx Ordering}
    (ok : ∀ s t, Agrees id (.ok (V.cmp (s.inst ρ) (t.inst ρ))) (cmp s t)) :
    ∀ {xs ys}, Agrees id (.ok (cmpAll (insts ρ xs) (insts ρ ys))) (orderFields cmp xs ys)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | s :: ss, t :: ts => by
    unfold orderFields
    rcases (ok s t).decided with h | ⟨_, h⟩ <;> rw [h] <;> try trivial
    simp only [insts, cmpAll, Sx.bind]
    cases V.cmp (s.inst ρ) (t.inst ρ) with
    | lt | gt => rfl
    | eq => exact orderFields_agrees (xs := ss) (ys := ts) ok

theorem memberOrder_agrees (sat : c.Sat ρ) : ∀ {n s t},
    Agrees id (.ok (V.cmp (s.inst ρ) (t.inst ρ))) (memberOrder c n s t)
  | 0, _, _ => trivial
  | n + 1, s, t => by
    unfold memberOrder
    split
    · rename_i hs ht
      rw [known_sound sat hs, known_sound sat ht]
      rfl
    · split
      · rename_i i xs j ys hs ht
        rw [fields_sound sat hs, fields_sound sat ht, V.cmp]
        cases ncmp i j with
        | lt | gt => rfl
        | eq => exact orderFields_agrees (xs := xs) (ys := ys) fun _ _ => memberOrder_agrees (n := n) sat
      · exact intOrder_agrees sat

theorem sInsert_agrees {s} (sat : c.Sat ρ) : ∀ {ts},
    Agrees (insts ρ) (.ok (insert (s.inst ρ) (insts ρ ts))) (sInsert c s ts)
  | [] => rfl
  | t :: ts => by
    unfold sInsert
    have ok := memberOrder_agrees (n := sameDepth) (s := s) (t := t) sat
    rcases ok.decided with h | ⟨_, h⟩ <;> rw [h] <;> try trivial
    simp only [insts, insert, Sx.bind]
    cases V.cmp (s.inst ρ) (t.inst ρ) with
    | lt | eq => rfl
    | gt =>
      exact Agrees.bind (k := fun vs => .ok (t.inst ρ :: vs))
        (sInsert_agrees (s := s) (ts := ts) sat) fun _ => rfl

theorem ordered_agrees (sat : c.Sat ρ) : ∀ {ss},
    Agrees (insts ρ) (.ok (toSet (insts ρ ss))) (sOrdered c ss)
  | [] => rfl
  | s :: ss => by
    exact Agrees.bind (k := fun vs => .ok (insert (s.inst ρ) vs))
      (ordered_agrees (ss := ss) sat) fun _ => sInsert_agrees sat

theorem sUnion_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .union (insts ρ ss)) (sUnion c ss) := by
  unfold sUnion
  split
  · split <;> try trivial
    split <;> try trivial
    rename_i ha hb
    simp only [insts, elems_sound sat ha, elems_sound sat hb, apply, opLists, ← insts_append]
    exact Agrees.map (k := V.list) (ordered_agrees sat) fun _ => rfl
  · exact union_agrees sat

theorem toSet_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .toSet (insts ρ ss)) (sToSet c ss) := by
  unfold sToSet
  split
  · split
    · rename_i gs us _ _ e
      obtain ⟨ea, ua⟩ := setOf_sound sat e
      simp only [insts, ea, apply, opList, toSet_same (pickOf_ascending ua), Agrees, Sv.inst, insts_val]
    · rename_i xs _ _ e
      split
      · rename_i vs r
        dsimp only
        cases k : bitsBy (fun u => someIs c u xs) (toSet vs) with
        | ok bs =>
          have same := bitsBy_sound (ρ := ρ) (g := fun u => mem u (there ρ xs)) (fun u b e => someIs_sound sat e) k
          simp only [Sx.bind, Agrees, insts, items_sound sat e, apply, opList, Sv.inst, insts_val, same, pickOf_filter]
          refine congrArg (fun l => Res.ok (V.list l)) (ascending_ext (toSet_ascending _)
            (ascending_filter _ (toSet_ascending _)) fun v => ?_)
          rw [mem_toSet, List.mem_filter, mem_toSet, mem_iff]
          exact ⟨fun m => ⟨ranges_sound sat r v m, m⟩, fun m => m.2⟩
        | fault => exact absurd k (bitsBy_fault fun _ => someIs_total)
        | need => trivial
      · split
        · rename_i he
          simp only [insts, elems_sound sat he, apply, opList]
          exact Agrees.map (k := V.list) (ordered_agrees sat) fun _ => rfl
        · exact gen_agrees sat
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem entry_sound {s k v} (sat : c.Sat ρ) (h : entry c s = some (k, v)) :
    ∃ t, s.inst ρ = .con t [k, v.inst ρ] := by
  unfold entry at h
  split at h
  · rename_i t _ _ e
    split at h <;> cases h
    rename_i k
    refine ⟨t, ?_⟩
    rw [fields_sound sat e]
    simp only [insts, known_sound sat k]
  · cases h

theorem keyOrder_agrees {k u} (sat : c.Sat ρ) :
    Agrees id (.ok (V.cmp (k.inst ρ) (u.inst ρ))) (keyOrder c k u) := by
  unfold keyOrder
  split
  · rename_i hk hu
    rw [known_sound sat hk, known_sound sat hu]
    rfl
  · split
    · exact undecided_agrees
    · exact intOrder_agrees sat

theorem find_agrees {k} (sat : c.Sat ρ) : ∀ {ss},
    Agrees (Option.map (Sv.inst ρ)) (.ok (find (k.inst ρ) (insts ρ ss))) (sFind c k ss)
  | [] => rfl
  | s :: ss => by
    unfold sFind
    split
    · rename_i t u v e
      have ok := keyOrder_agrees (k := k) (u := u) sat
      rcases ok.decided with h | ⟨_, h⟩ <;> rw [h] <;> try trivial
      simp only [insts, fields_sound sat e, find, Sx.bind]
      cases cmp : V.cmp (k.inst ρ) (u.inst ρ) with
      | eq => rfl
      | lt | gt => exact find_agrees sat (ss := ss)
    · exact undecided_agrees

theorem get_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .get (insts ρ ss)) (sGet c ss) := by
  unfold sGet
  split
  · split
    · rename_i ha
      simp only [insts, elems_sound sat ha, apply, opListWith]
      refine Agrees.bind (r := .ok (find _ _)) (k := orFault) (find_agrees sat) fun a => ?_
      cases a <;> exact rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem hasKey_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .hasKey (insts ρ ss)) (sHasKey c ss) := by
  unfold sHasKey
  split
  · split
    · rename_i ha
      simp only [insts, elems_sound sat ha, apply, opListWith]
      refine (find_agrees sat).map (k := fun r => V.bool r.isSome) fun a => ?_
      cases a <;> rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem putIn_agrees {k v} (sat : c.Sat ρ) : ∀ {ss},
    Agrees (insts ρ) (.ok (put (k.inst ρ) (v.inst ρ) (insts ρ ss))) (sPutIn c k v ss)
  | [] => rfl
  | s :: ss => by
    unfold sPutIn
    split
    · rename_i t u v e
      have ok := keyOrder_agrees (k := k) (u := u) sat
      rcases ok.decided with h | ⟨_, h⟩ <;> rw [h] <;> try trivial
      simp only [insts, fields_sound sat e, put, Sx.bind]
      cases cmp : V.cmp (k.inst ρ) (u.inst ρ) with
      | lt => simp only [Agrees, insts, fields_sound sat e]; rfl
      | eq => rw [cmp_eq.mp cmp]; rfl
      | gt =>
        exact Agrees.bind (r := .ok _) (k := fun ys => .ok (_ :: ys)) (putIn_agrees sat (ss := ss))
          fun a => by simp only [Agrees, insts, fields_sound sat e]
    · exact undecided_agrees

private theorem put_before_rows {k v} (sat : c.Sat ρ) : ∀ {xs}, rowsAfter c k xs = true →
    put k v (there ρ xs) = pairOf k v :: there ρ xs
  | [], _ => rfl
  | x :: xs, h => by
    unfold rowsAfter at h
    split at h <;> try contradiction
    rename_i u w e
    obtain ⟨t, he⟩ := entry_sound sat e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases g : x.1.inst ρ with
    | false =>
      simp only [there, g, Bool.false_eq_true, ↓reduceIte]
      exact put_before_rows sat h.2
    | true =>
      simp only [there, g, ↓reduceIte, he, put, h.1, pairOf]

private theorem putSlot_sound {k v} (sat : c.Sat ρ) : ∀ {xs ys}, putSlot c k v xs = some ys →
    put k (v.inst ρ) (there ρ xs) = there ρ ys
  | [], _, h => by cases h
  | x :: xs, ys, h => by
    unfold putSlot at h
    split at h <;> try contradiction
    rename_i u w e
    obtain ⟨t, he⟩ := entry_sound sat e
    cases cmp : V.cmp k u with
    | lt => simp [cmp] at h
    | gt =>
      simp only [cmp, Option.map_eq_some_iff] at h
      obtain ⟨zs, hz, rfl⟩ := h
      have ih := putSlot_sound sat hz
      cases g : x.1.inst ρ <;> simp only [there, g, Bool.false_eq_true, ↓reduceIte, he, put, cmp, ih]
    | eq =>
      simp only [cmp] at h
      split at h <;> cases h
      rename_i later
      change put k (v.inst ρ) (there ρ (x :: xs)) = pairOf k (v.inst ρ) :: there ρ xs
      cases g : x.1.inst ρ with
      | false =>
        simp only [there, g, Bool.false_eq_true, ↓reduceIte]
        exact put_before_rows sat later
      | true =>
        simp only [there, g, ↓reduceIte, he, put, cmp, pairOf]

theorem put_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .put (insts ρ ss)) (sPut c ss) := by
  unfold sPut
  split
  · split
    · rename_i ha
      simp only [insts, elems_sound sat ha, apply, opPut]
      exact (putIn_agrees sat).map (k := V.list) fun _ => rfl
    · split
      · rename_i xs key ha hk
        split
        · rename_i ys hy
          simp only [insts, items_sound sat ha, known_sound sat hk, apply, opPut,
            Agrees, itemsSv_inst, putSlot_sound sat hy]
        · exact gen_agrees sat
      · exact gen_agrees sat
  · exact gen_agrees sat

theorem keysOf_agrees (sat : c.Sat ρ) : ∀ {ss},
    Agrees (insts ρ) (.ok (keysOf (insts ρ ss))) (sKeysOf c ss)
  | [] => rfl
  | s :: ss => by
    unfold sKeysOf
    split
    · rename_i e
      obtain ⟨t, e⟩ := entry_sound sat e
      simp only [insts, e, keysOf, List.filterMap_cons]
      exact Agrees.bind (r := .ok _) (k := fun ys => .ok (_ :: ys)) (keysOf_agrees sat (ss := ss))
        fun a => rfl
    · exact undecided_agrees

theorem removeItems_agrees {k} (sat : c.Sat ρ) : ∀ {xs},
    Agrees (there ρ) (.ok (without (there ρ xs) (k.inst ρ))) (sRemoveItems c k xs)
  | [] => rfl
  | x :: xs => by
    unfold sRemoveItems
    split
    · rename_i t u v e
      have h := same_tells (n := sameDepth) (a := k) (b := u) sat
      cases eq : c.same sameDepth k u with
      | need => trivial
      | fault => rw [eq] at h; exact h.elim
      | ok hit =>
        rw [eq] at h
        have same : (k.inst ρ).same (u.inst ρ) = hit := bool_ext (same_iff.trans h.symm)
        have rest := removeItems_agrees (k := k) (xs := xs) sat
        cases r : sRemoveItems c k xs with
        | need => trivial
        | fault => rw [r] at rest; cases rest
        | ok zs =>
          rw [r] at rest
          have rz := Res.ok.inj rest
          unfold without at rz
          cases hit <;> cases g : x.1.inst ρ
          · simp only [Sx.bind, Agrees, there, g, Bool.false_eq_true, ↓reduceIte, without, rz]
          · simp only [Sx.bind, Agrees, there, g, ↓reduceIte, without, List.filter_cons,
              fields_sound sat e, insts, same, Bool.not_false, Bool.false_eq_true, rz]
          · simp only [Sx.bind, Agrees, there, g, Bool.false_eq_true, ↓reduceIte, without, rz]
          · simp only [Sx.bind, Agrees, there, g, ↓reduceIte, without, List.filter_cons,
              fields_sound sat e, insts, same, Bool.not_true, Bool.false_eq_true, rz]
    · rename_i p hne e
      obtain ⟨t, as⟩ := p
      have rest := removeItems_agrees (k := k) (xs := xs) sat
      cases r : sRemoveItems c k xs with
      | need => trivial
      | fault => rw [r] at rest; cases rest
      | ok zs =>
        rw [r] at rest
        have rz := Res.ok.inj rest
        unfold without at rz
        have keep : without (V.con t (insts ρ as) :: there ρ xs) (k.inst ρ) =
            V.con t (insts ρ as) :: without (there ρ xs) (k.inst ρ) := by
          cases as with
          | nil => rfl
          | cons a as => cases as with
            | nil => rfl
            | cons b as => cases as with
              | nil => exact absurd rfl (hne t a b)
              | cons _ _ => rfl
        cases g : x.1.inst ρ
        · simp only [Sx.bind, Agrees, there, g, Bool.false_eq_true, ↓reduceIte, without, rz]
        · simp only [Sx.bind, Agrees, there, g, ↓reduceIte, fields_sound sat e, keep]
          simp only [without, rz]
    · exact undecided_agrees

theorem remove_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .remove (insts ρ ss)) (sRemove c ss) := by
  unfold sRemove
  split
  · split
    · rename_i hx
      simp only [insts, items_sound sat hx, apply, opListWith]
      exact Agrees.map (k := V.list) (removeItems_agrees sat) fun _ => itemsSv_inst.symm
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem keys_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .keys (insts ρ ss)) (sKeys c ss) := by
  unfold sKeys
  split
  · split
    · rename_i ha
      simp only [insts, elems_sound sat ha, apply, opList]
      exact (keysOf_agrees sat).map (k := V.list) fun _ => rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem setNth_sound {v} : ∀ {ss i}, setNth (v.inst ρ) (insts ρ ss) i = (sSetNth v ss i).map (insts ρ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | s :: ss, i + 1 => by
    simp only [insts, setNth, sSetNth, setNth_sound (ss := ss) (i := i)]
    cases sSetNth v ss i <;> rfl

theorem walk_agrees (sat : c.Sat ρ) : ∀ {ss} {a : Atom}, 0 ≤ a.eval ρ →
    Agrees (Sv.inst ρ) (orFault (nth (insts ρ ss) (a.eval ρ).toNat)) (sWalk c a ss)
  | [], _, _ => rfl
  | s :: ss, a, le => by
    have here := le_agrees (a := a) (b := .const 0) sat
    rw [const_eval] at here
    unfold sWalk
    cases k : c.le a (.const 0) with
    | fault => rw [k] at here; cases here
    | need => trivial
    | ok b =>
      rw [k] at here
      injection here with here
      cases b with
      | true =>
        have := ile_iff.mp here
        rw [show (a.eval ρ).toNat = 0 by omega]
        exact rfl
      | false =>
        have more : ¬ a.eval ρ ≤ 0 := fun h => by rw [ile_iff.mpr h] at here; cases here
        have less : (a.sub (.const 1)).eval ρ = a.eval ρ - 1 := by rw [sub_eval, const_eval]
        have rest := walk_agrees sat (ss := ss) (a := a.sub (.const 1)) (by omega)
        rw [less] at rest
        rw [show (a.eval ρ).toNat = (a.eval ρ - 1).toNat + 1 by omega]
        exact rest

theorem place_agrees {ss i other} (sat : c.Sat ρ) (rest : Agrees (Sv.inst ρ) (opAt (insts ρ ss) (i.inst ρ)) other) :
    Agrees (Sv.inst ρ) (opAt (insts ρ ss) (i.inst ρ)) (sPlace c ss i other) := by
  unfold sPlace
  split <;> try exact rest
  rename_i a e
  split <;> try exact rest
  rw [form_sound sat e]
  have sign := le_agrees (a := .const 0) (b := a) sat
  rw [const_eval] at sign
  cases k : c.le (.const 0) a with
  | fault => rw [k] at sign; cases sign
  | need => trivial
  | ok b =>
    rw [k] at sign
    injection sign with sign
    cases b with
    | true =>
      have le := ile_iff.mp sign
      have pos : isNeg (a.eval ρ) = false := by
        cases h : isNeg (a.eval ρ) with
        | false => rfl
        | true => exact absurd (ilt_iff.mp h) (by omega)
      simp only [opAt, pos]
      exact walk_agrees sat le
    | false =>
      have neg : isNeg (a.eval ρ) = true := ilt_iff.mpr (by
        have : ¬ 0 ≤ a.eval ρ := fun h => by rw [ile_iff.mpr h] at sign; cases sign
        omega)
      simp only [opAt, neg]
      exact rfl

theorem cut_agrees (sat : c.Sat ρ) {a : Atom} : ∀ {n lo : Nat},
    lo ≤ a.eval ρ → a.eval ρ ≤ (lo : Int) + n →
    Agrees id (.ok (a.eval ρ).toNat) (sCut c a lo n)
  | 0, lo, low, high => by
    simp only [sCut, Agrees, id_eq, Res.ok.injEq]
    omega
  | n + 1, lo, low, high => by
    have here := le_agrees (a := a) (b := .const lo) sat
    rw [const_eval] at here
    unfold sCut
    cases h : c.le a (.const lo) with
    | need => trivial
    | fault => rw [h] at here; cases here
    | ok b =>
      rw [h] at here
      have hb : ile (a.eval ρ) lo = b := Res.ok.inj here
      cases b with
      | true =>
        have := ile_iff.mp hb
        rw [show (a.eval ρ).toNat = lo by omega]
        exact rfl
      | false =>
        have : ¬ a.eval ρ ≤ lo := fun he => by rw [ile_iff.mpr he] at hb; cases hb
        exact cut_agrees sat (a := a) (lo := lo + 1) (n := n) (by omega) (by omega)

theorem slice_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .slice (insts ρ ss)) (sSlice c ss) := by
  unfold sSlice
  split <;> try exact gen_agrees sat
  split <;> try exact gen_agrees sat
  rename_i xs x y hs hx hy
  simp only [insts, elems_sound sat hs, form_sound sat hx, form_sound sat hy, apply, opSlice, insts_length]
  have neg := lt_agrees (a := x) (b := .const 0) sat
  have back := lt_agrees (a := y) (b := x) sat
  have past := lt_agrees (a := .const xs.length) (b := y) sat
  rw [const_eval] at neg past
  rcases neg.decided with h | ⟨_, h⟩ <;> rw [h] <;> try trivial
  rcases back.decided with k | ⟨_, k⟩ <;> rw [k] <;> try trivial
  rcases past.decided with m | ⟨_, m⟩ <;> rw [m] <;> try trivial
  simp only [Sx.bind]
  split <;> split <;> try contradiction
  · exact rfl
  · rename_i valid
    simp only [Bool.or_eq_true, ilt_iff] at valid
    have left := cut_agrees sat (a := x) (lo := 0) (n := xs.length) (by omega) (by omega)
    have right := cut_agrees sat (a := y) (lo := (x.eval ρ).toNat) (n := xs.length - (x.eval ρ).toNat)
      (by omega) (by omega)
    rcases left.decided with i | ⟨_, i⟩ <;> rw [i] <;> try trivial
    simp only
    rcases right.decided with j | ⟨_, j⟩ <;> rw [j] <;> try trivial
    simp [Agrees, Sv.inst, insts_map, List.map_drop, List.map_take]

theorem at_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .at (insts ρ ss)) (sAt c ss) := by
  unfold sAt
  split
  · split
    · rename_i ha hk
      simp only [insts, elems_sound sat ha, known_sound sat hk, apply, opListWith, opAt, insts_nth]
      split
      · exact rfl
      · split <;> (rename_i e; rw [e]; exact rfl)
    · rename_i a i _ _ _ ha _
      have rest := gen_agrees (o := .at) (ss := [a, i]) sat
      simp only [insts, elems_sound sat ha, apply, opListWith] at rest ⊢
      exact place_agrees sat rest
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem setAt_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .setAt (insts ρ ss)) (sSetAt c ss) := by
  unfold sSetAt
  split
  · split
    · rename_i ha hk
      simp only [insts, elems_sound sat ha, known_sound sat hk, apply, opSetAt, setNth_sound]
      split
      · exact rfl
      · split <;> (rename_i e; rw [e]; exact rfl)
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem push_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .push (insts ρ ss)) (sPush c ss) := by
  unfold sPush
  split
  · split
    · rename_i ha
      simp only [insts, elems_sound sat ha, apply, opListWith, Agrees, Sv.inst, insts_append]
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem head_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .head (insts ρ ss)) (sHead c ss) := by
  unfold sHead
  split
  · split
    · rename_i ha; simp only [insts, elems_sound sat ha]; exact rfl
    · rename_i ha; simp only [insts, elems_sound sat ha]; exact rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem min_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .min (insts ρ ss)) (sHead c ss) := head_agrees sat

private theorem insts_getLast? {ρ} : ∀ {ss}, (insts ρ ss).getLast? = ss.getLast?.map (Sv.inst ρ)
  | [] => rfl
  | [_] => rfl
  | _ :: t :: ss => by
    simp only [insts, List.getLast?_cons_cons]
    exact insts_getLast? (ss := t :: ss)

theorem max_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .max (insts ρ ss)) (sMax c ss) := by
  unfold sMax
  split
  · split
    · rename_i xs ha
      simp only [insts, elems_sound sat ha, apply, opList, insts_getLast?]
      cases xs.getLast? <;> exact rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem tail_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .tail (insts ρ ss)) (sTail c ss) := by
  unfold sTail
  split
  · split
    · rename_i ha; simp only [insts, elems_sound sat ha]; exact rfl
    · rename_i ha; simp only [insts, elems_sound sat ha]; exact rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem concat_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .concat (insts ρ ss)) (sConcat c ss) := by
  unfold sConcat
  split
  · split
    · rename_i ha hb
      simp only [insts, elems_sound sat ha, elems_sound sat hb, apply, opLists, Agrees, Sv.inst,
        insts_append]
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem proj_agrees {i ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply (.proj i) (insts ρ ss)) (sProj c i ss) := by
  unfold sProj
  split
  · split
    · rename_i ha
      rename_i xs
      simp only [insts, fields_sound sat ha, apply, opProj, insts_nth]
      cases nth xs i <;> first | exact rfl | trivial
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem build_agrees (sat : c.Sat ρ) : ∀ {ss}, Agrees (insts ρ) (buildMap (insts ρ ss)) (sBuild c ss)
  | [] => rfl
  | s :: ss => by
    unfold sBuild
    split
    · rename_i k v e
      obtain ⟨t, e⟩ := entry_sound sat e
      simp only [insts, e, buildMap]
      refine (build_agrees sat (ss := ss)).bind fun m => ?_
      refine Agrees.bind (r := .ok (find k (insts ρ m))) (k := fun r => match r with
        | some _ => .fault
        | none => .ok (put k (v.inst ρ) (insts ρ m))) (find_agrees (k := .val k) sat) fun a => ?_
      cases a with
      | some => exact rfl
      | none => exact putIn_agrees sat
    · exact undecided_agrees

theorem toMap_agrees {ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply .toMap (insts ρ ss)) (sToMap c ss) := by
  unfold sToMap
  split
  · split
    · rename_i ha
      split
      · exact gen_agrees sat
      · simp only [insts, elems_sound sat ha, apply, opList, opToMap]
        exact (build_agrees sat).bind fun _ => rfl
    · exact gen_agrees sat
  · exact gen_agrees sat

theorem apply_agrees {o ss} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (apply o (insts ρ ss)) (sapply c o ss) := by
  unfold sapply
  split
  · exact not_agrees sat
  · exact eq_agrees sat
  · exact ne_agrees sat
  · exact arith_agrees sat
  · exact wrapping_agrees sat
  · exact saturating_agrees sat
  · exact neg_agrees sat
  · exact cast_agrees sat
  · exact rel_agrees sat
  · exact sum_agrees sat
  · exact len_agrees sat
  · exact isEmpty_agrees sat
  · exact mem_agrees sat
  · exact sUnion_agrees sat
  · exact sInter_agrees sat
  · exact sDiff_agrees sat
  · exact subset_agrees sat
  · exact min_agrees sat
  · exact max_agrees sat
  · exact get_agrees sat
  · exact hasKey_agrees sat
  · exact put_agrees sat
  · exact remove_agrees sat
  · exact keys_agrees sat
  · exact at_agrees sat
  · exact slice_agrees sat
  · exact setAt_agrees sat
  · exact push_agrees sat
  · exact head_agrees sat
  · exact tail_agrees sat
  · exact concat_agrees sat
  · exact proj_agrees sat
  · exact toSet_agrees sat
  · exact toMap_agrees sat
  · exact gen_agrees sat

/-! ## Patterns -/

/-- What a match binds. -/
def envOf (ρ : Nat → V) : Option (List Sv) → Option (List V) := Option.map (insts ρ)

theorem fields_agrees {f : Pat → V → List V → Option (List V)} {g : Pat → Sv → List Sv → Bound}
    (h : ∀ p s env, Agrees (envOf ρ) (.ok (f p (s.inst ρ) (insts ρ env))) (g p s env)) :
    ∀ {ps ss env}, Agrees (envOf ρ) (.ok (fields f ps (insts ρ ss) (insts ρ env)))
      (sFields g ps ss env)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, s :: ss, env => by
    have one := h p s env
    unfold sFields
    simp only [insts, fields]
    cases e : g p s env with
    | ok r =>
      rw [e] at one
      rw [Res.ok.inj one]
      cases r with
      | none => exact rfl
      | some => exact fields_agrees h
    | fault => rw [e] at one; cases one
    | need => trivial

theorem first_agrees {f : Pat → Option (List V)} {g : Pat → Bound}
    (h : ∀ p, Agrees (envOf ρ) (.ok (f p)) (g p)) :
    ∀ {ps}, Agrees (envOf ρ) (.ok (ps.findSome? f)) (sFirst g ps)
  | [] => rfl
  | p :: ps => by
    have one := h p
    unfold sFirst
    simp only [List.findSome?_cons]
    cases e : g p with
    | ok r =>
      rw [e] at one
      rw [Res.ok.inj one]
      cases r with
      | none => exact first_agrees h
      | some => exact rfl
    | fault => rw [e] at one; cases one
    | need => trivial

theorem matches_agrees (sat : c.Sat ρ) : ∀ {n p s env},
    Agrees (envOf ρ) (.ok (matches_ n p (s.inst ρ) (insts ρ env))) (sMatches c n p s env)
  | 0, _, _, _ => trivial
  | n + 1, p, s, env => by
    cases p <;> simp only [matches_, sMatches]
    · exact rfl
    · exact rfl
    · rename_i w
      have h := same_agrees (n := sameDepth) (a := .val w) (b := s) sat
      cases e : c.same sameDepth (.val w) s with
      | ok b =>
        rw [e] at h
        have h : w.same (s.inst ρ) = b := Res.ok.inj h
        rw [h]
        cases b <;> exact rfl
      | fault => rw [e] at h; cases h
      | need => trivial
    · cases e : s.fields c with
      | some x =>
        simp only [fields_sound sat e]
        split
        · exact fields_agrees fun p s env => matches_agrees sat
        · exact rfl
      | none => exact undecided_agrees
    · exact first_agrees fun p => matches_agrees sat

/-! ## Stored and ranged values -/

theorem allOk_agrees {α β} {i : α → β} {f : β → Res Bool} {g : α → Sx Bool}
    (h : ∀ a, Agrees id (f (i a)) (g a)) : ∀ {xs}, Agrees id (allOk f (xs.map i)) (allS g xs)
  | [] => rfl
  | x :: xs => by
    have one := h x
    unfold allS
    simp only [List.map_cons, allOk]
    cases e : g x with
    | ok b =>
      rw [e] at one
      rw [show f (i x) = _ from one]
      cases b
      · exact rfl
      · exact allOk_agrees h
    | fault => rw [e] at one; rw [show f (i x) = _ from one]; exact rfl
    | need => trivial

theorem byDomain_agrees {f : V → Res Bool} {s rest} (sat : c.Sat ρ)
    (h : Agrees id (f (s.inst ρ)) rest) : Agrees id (f (s.inst ρ)) (byDomain c f s rest) := by
  unfold byDomain
  split
  · rename_i e
    rw [← head_inst sat, e]
    refine lift_agrees ?_
    simp only [Sv.inst]
    cases f _ <;> rfl
  · rename_i i e
    split
    · rename_i vs d
      split
      · rename_i all
        have m := List.all_eq_true.mp all _ (sat.1 i _ d)
        rw [← head_inst sat, e]
        simp only [Sv.inst]
        unfold holds at m
        split at m
        · assumption
        · cases m
      · trivial
    · exact h
  · exact h

theorem zip_insts {ts : List Ty} : ∀ {ss}, ts.zip (insts ρ ss) =
    (ts.zip ss).map fun (t, s) => (t, s.inst ρ) := by
  induction ts with
  | nil => intro ss; rfl
  | cons t ts ih => intro ss; cases ss <;> simp [insts, ih]

theorem allOk_pick {α} {f : α → Res Bool} : ∀ {bs xs}, allOk f xs = .ok true → allOk f (pickOf bs xs) = .ok true
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | b :: bs, x :: xs, h => by
    unfold allOk at h
    split at h
    · rename_i e
      simp only [pickOf]
      split
      · simp only [allOk, e]; exact allOk_pick h
      · exact allOk_pick h
    · rename_i no; exact absurd h no

theorem some_agrees {f : V → Res Bool} {g : Sv → Sx Bool} {s : Sv} {r : V → Res Bool} (sat : c.Sat ρ)
    (h : ∀ s, Agrees id (f (s.inst ρ)) (g s)) (is_ : ∀ vs, r (.list vs) = allOk f vs) :
    Agrees id (r (s.inst ρ)) (someS c s (allS g)) := by
  rw [← head_inst sat]
  unfold someS
  split
  · rename_i xs e
    split
    · rename_i k
      have all := allOk_agrees (i := Sv.inst ρ) h (xs := xs)
      rw [k, ← insts_map] at all
      rw [e, Sv.inst, is_]
      exact allOk_pick all
    · exact undecided_agrees
  · exact undecided_agrees

theorem natural_agrees {defs} (sat : c.Sat ρ) : ∀ {n t s},
    Agrees id (natural defs n t (s.inst ρ)) (sNatural defs c n t s)
  | 0, _, _ => trivial
  | n + 1, t, s => by
    unfold sNatural
    refine byDomain_agrees (f := natural defs (n + 1) t) sat ?_
    split
    · split
      · rename_i a e
        rw [form_sound sat e]
        have h := le_tells (a := .const 0) (b := a) sat
        rw [const_eval] at h
        simp only [natural]
        cases k : c.le (.const 0) a with
        | ok b =>
          rw [k] at h
          cases b with
          | true =>
            have : isNeg (a.eval ρ) = false := by
              have := h.mp rfl
              unfold isNeg
              cases l : ilt (a.eval ρ) 0
              · rfl
              · have := ilt_iff.mp l; omega
            rw [this]; exact rfl
          | false =>
            have : isNeg (a.eval ρ) = true := by
              have : ¬ 0 ≤ a.eval ρ := fun x => by cases h.mpr x
              exact ilt_iff.mpr (by omega)
            rw [this]; exact rfl
        | fault => rw [k] at h; exact h.elim
        | need => trivial
      · exact undecided_agrees
    · split
      · rename_i e
        rw [fields_sound sat e, insts_map]
        exact allOk_agrees fun s => natural_agrees sat
      · exact undecided_agrees
    · split
      · rename_i e
        rw [fields_sound sat e, insts_map]
        exact allOk_agrees fun s => natural_agrees sat
      · exact undecided_agrees
    · split
      · rename_i e
        rw [fields_sound sat e]
        simp only [natural, zip_insts]
        exact allOk_agrees fun (t, s) => natural_agrees sat
      · exact undecided_agrees
    · split
      · rename_i e
        rw [elems_sound sat e, insts_map]
        exact allOk_agrees fun s => natural_agrees sat
      · exact some_agrees (r := natural defs (n + 1) _) sat (fun s => natural_agrees sat) fun _ => rfl
    · split
      · rename_i e
        rw [elems_sound sat e, insts_map]
        exact allOk_agrees fun s => natural_agrees sat
      · exact some_agrees (r := natural defs (n + 1) _) sat (fun s => natural_agrees sat) fun _ => rfl
    · split
      · rename_i e
        rw [elems_sound sat e, insts_map]
        exact allOk_agrees fun s => natural_agrees sat
      · exact undecided_agrees
    · rename_i a b d e f g h
      cases t <;> first
        | exact rfl
        | exact (a rfl).elim
        | exact (b _ rfl).elim
        | exact (d _ _ rfl).elim
        | exact (e _ rfl).elim
        | exact (f _ rfl).elim
        | exact (g _ rfl).elim
        | exact (h _ _ rfl).elim

theorem within_agrees {defs} (sat : c.Sat ρ) : ∀ {n t s},
    Agrees id (within defs n t (s.inst ρ)) (sWithin defs c n t s)
  | 0, _, _ => trivial
  | n + 1, t, s => by
    unfold sWithin
    split
    · simp only [within]; exact rfl
    · refine byDomain_agrees (f := within defs (n + 1) t) sat ?_
      split
      · rename_i a b _
        split
        · rename_i x e
          rw [form_sound sat e]
          simp only [within]
          have lo := le_agrees (a := .const a) (b := x) sat
          have hi := le_agrees (a := x) (b := .const b) sat
          rw [const_eval] at lo hi
          cases k : c.le (.const a) x with
          | ok p =>
            rw [k] at lo
            rw [show ile a (x.eval ρ) = p from Res.ok.inj lo]
            cases p
            · exact rfl
            · exact hi
          | fault => rw [k] at lo; cases lo
          | need => trivial
        · exact undecided_agrees
      · split
        · rename_i e
          rw [fields_sound sat e]
          simp only [within, insts_length]
          generalize (nth defs _).bind _ = found
          cases found with
          | some ts =>
            dsimp only
            split
            · rw [zip_insts]
              exact allOk_agrees fun (t, s) => within_agrees sat
            · trivial
          | none => trivial
        · exact undecided_agrees
      · split
        · rename_i e
          rw [fields_sound sat e, insts_map]
          exact allOk_agrees fun s => within_agrees sat
        · exact undecided_agrees
      · split
        · rename_i e
          rw [fields_sound sat e, insts_map]
          exact allOk_agrees fun s => within_agrees sat
        · exact undecided_agrees
      · split
        · rename_i e
          rw [fields_sound sat e]
          simp only [within, insts_length]
          split
          · rw [zip_insts]
            exact allOk_agrees fun (t, s) => within_agrees sat
          · trivial
        · exact undecided_agrees
      · split
        · rename_i e
          rw [elems_sound sat e, insts_map]
          exact allOk_agrees fun s => within_agrees sat
        · exact some_agrees (r := within defs (n + 1) _) sat (fun s => within_agrees sat) fun _ => rfl
      · split
        · rename_i e
          rw [elems_sound sat e, insts_map]
          exact allOk_agrees fun s => within_agrees sat
        · exact some_agrees (r := within defs (n + 1) _) sat (fun s => within_agrees sat) fun _ => rfl
      · split
        · rename_i e
          rw [elems_sound sat e, insts_map]
          exact allOk_agrees fun s => within_agrees sat
        · exact some_agrees (r := within defs (n + 1) _) sat (fun s => within_agrees sat) fun _ => rfl
      all_goals first
        | exact undecided_agrees
        | (split
           · rename_i e
             rw [form_sound sat e]
             exact rfl
           · exact undecided_agrees)

/-! ## Evaluation -/

theorem evals_cons {f : Core → Res V} {e es} : evals f (e :: es) =
    (f e).bind fun v => (evals f es).bind fun vs => .ok (v :: vs) := by
  simp only [evals]
  cases f e with
  | ok v => cases evals f es <;> rfl
  | _ => rfl

theorem evals_agrees {f : Core → Res V} {g : Core → Sr}
    (h : ∀ e, Agrees (Sv.inst ρ) (f e) (g e)) : ∀ {es}, Agrees (insts ρ) (evals f es) (sEvals g es)
  | [] => rfl
  | e :: es => by
    rw [evals_cons]
    exact (h e).bind fun s => (evals_agrees h).bind fun ss => rfl

theorem elements_agrees {r s} (sat : c.Sat ρ) (h : Agrees (Sv.inst ρ) r s) :
    Agrees (insts ρ) (elements r) (sElements c s) := by
  cases s with
  | ok a =>
    rw [show r = _ from h]
    simp only [sElements, Sx.bind]
    split
    · rename_i e; rw [elems_sound sat e]; exact rfl
    · exact undecided_agrees
  | fault => rw [show r = _ from h]; exact rfl
  | need => trivial

/-- A Boolean that a term gives, taken apart. -/
theorem truth_cases {r : Res V} {s : Sr} (sat : c.Sat ρ) (h : Agrees (Sv.inst ρ) r s) :
    match s.bind (Sv.truth c) with
    | .ok b => r = .ok (.bool b)
    | .fault => r = .fault
    | .need _ => True := by
  cases s with
  | ok a =>
    rw [show r = _ from h]
    simp only [Sx.bind]
    cases e : a.truth c with
    | ok b => simp only [truth_sound sat e]
    | fault => exact (truth_fault e).elim
    | need => trivial
  | fault => exact h
  | need => trivial

theorem bind_assoc {α β γ} {r : Sx α} {f : α → Sx β} {g : β → Sx γ} :
    (r.bind fun a => (f a).bind g) = (r.bind f).bind g := by cases r <;> rfl

theorem quant_agrees {all} {f : V → Res V} {g : Sv → Sr} (sat : c.Sat ρ)
    (h : ∀ s, Agrees (Sv.inst ρ) (f (s.inst ρ)) (g s)) :
    ∀ {ss}, Agrees (Sv.inst ρ) (quant all f (insts ρ ss)) (sQuant c all g ss)
  | [] => rfl
  | s :: ss => by
    have one := truth_cases sat (h s)
    have rest := quant_agrees (all := all) sat h (ss := ss)
    unfold sQuant
    simp only [insts, quant]
    rw [bind_assoc]
    cases e : (g s).bind (Sv.truth c) with
    | ok b =>
      rw [e] at one
      simp only [one, Sx.bind]
      cases all <;> cases b <;> first | exact rest | exact rfl
    | fault => rw [e] at one; simp only [one]; exact rfl
    | need => trivial

theorem range_ints {a : Int} : ∀ {n}, (List.range n).map (fun k => V.int (a + Int.ofNat k)) = (intsFrom a n).map V.int := by
  intro n
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, intsFrom, ← ih]
    congr 1
    · simp
    · refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp, Int.ofNat_eq_natCast, V.int.injEq]
      omega

/-- What is left of a range from `a` to `b` when the integers below `z` are gone. -/
def rest (a b z : Int) : List V := (intsFrom (max z a) (b + 1 - max z a).toNat).map V.int

theorem rest_out {a b z : Int} (h : ¬ (a ≤ z ∧ z ≤ b)) : rest a b z = rest a b (z + 1) := by
  unfold rest
  by_cases k : z < a
  · rw [show max z a = max (z + 1) a by omega]
  · rw [show (b + 1 - max z a).toNat = 0 by omega, show (b + 1 - max (z + 1) a).toNat = 0 by omega]
    rfl

theorem rest_in {a b z : Int} (h : a ≤ z ∧ z ≤ b) : rest a b z = .int z :: rest a b (z + 1) := by
  unfold rest
  rw [show max z a = z by omega, show max (z + 1) a = z + 1 by omega,
    show (b + 1 - z).toNat = (b + 1 - (z + 1)).toNat + 1 by omega]
  rfl

theorem inside_sound {x y : Atom} {z b} (sat : c.Sat ρ) (h : sInside c x y z = .ok b) :
    b = true ↔ x.eval ρ ≤ z ∧ z ≤ y.eval ρ := by
  have lo := le_agrees (a := x) (b := .const z) sat
  have hi := le_agrees (a := .const z) (b := y) sat
  rw [const_eval] at lo hi
  unfold sInside at h
  cases k : c.le x (.const z) with
  | fault => rw [k] at h; cases h
  | need => rw [k] at h; cases h
  | ok b' =>
    rw [k] at h lo
    injection lo with lo
    cases b' with
    | false =>
      cases h
      have : ¬ x.eval ρ ≤ z := fun e => by rw [ile_iff.mpr e] at lo; cases lo
      simp only [Bool.false_eq_true, false_iff]; omega
    | true =>
      have low := ile_iff.mp lo
      change c.le (.const z) y = .ok b at h
      rw [h] at hi
      injection hi with hi
      change ile z (y.eval ρ) = b at hi
      rw [← hi, ile_iff]
      exact ⟨fun e => ⟨low, e⟩, fun e => e.2⟩

theorem inside_fault {x y : Atom} {z} (sat : c.Sat ρ) : sInside c x y z ≠ .fault := by
  intro h
  have lo := le_agrees (a := x) (b := .const z) sat
  have hi := le_agrees (a := .const z) (b := y) sat
  unfold sInside at h
  cases k : c.le x (.const z) with
  | fault => rw [k] at lo; cases lo
  | need => rw [k] at h; cases h
  | ok b =>
    rw [k] at h
    cases b with
    | false => cases h
    | true => rw [show c.le (.const z) y = .fault from h] at hi; cases hi

theorem spanned_agrees {all} {f : V → Res V} {g : Sv → Sr} {x y : Atom} (sat : c.Sat ρ)
    (h : ∀ s, Agrees (Sv.inst ρ) (f (s.inst ρ)) (g s)) : ∀ {n z}, y.eval ρ < z + Int.ofNat n →
    Agrees (Sv.inst ρ) (quant all f (rest (x.eval ρ) (y.eval ρ) z)) (sSpanned c all g x y (intsFrom z n))
  | 0, z, over => by
    unfold rest
    rw [show (y.eval ρ + 1 - max z (x.eval ρ)).toNat = 0 by simp only [Int.ofNat_eq_natCast] at over; omega]
    exact rfl
  | n + 1, z, over => by
    have later := spanned_agrees (all := all) sat h (x := x) (y := y) (n := n) (z := z + 1)
      (by simp only [Int.ofNat_eq_natCast] at over ⊢; omega)
    have one := truth_cases sat (h (.val (.int z)))
    simp only [intsFrom, sSpanned]
    -- Where the body does not decide, it makes no difference whether the integer is there.
    have go : ∀ r : Sx Bool, (∀ b, r = .ok b → b = true ∧ x.eval ρ ≤ z ∧ z ≤ y.eval ρ) → r ≠ .fault →
        Agrees (Sv.inst ρ) (quant all f (rest (x.eval ρ) (y.eval ρ) z))
          (sTried all r ((g (.val (.int z))).bind (Sv.truth c)) (sSpanned c all g x y (intsFrom (z + 1) n))) := by
      intro r known sane
      unfold sTried
      cases e : (g (.val (.int z))).bind (Sv.truth c) with
      | need => trivial
      | fault =>
        rw [e] at one
        cases r with
        | fault => exact absurd rfl sane
        | need => trivial
        | ok b =>
          rw [rest_in (known b rfl).2]
          simp only [quant, show f (.int z) = _ from one]
          exact rfl
      | ok b =>
        rw [e] at one
        by_cases here : x.eval ρ ≤ z ∧ z ≤ y.eval ρ
        · rw [rest_in here]
          simp only [quant, show f (.int z) = _ from one]
          cases all <;> cases b <;> first | exact later | (cases r <;> first | exact absurd rfl sane | trivial | exact rfl)
        · rw [rest_out here]
          cases all <;> cases b <;> first
            | exact later
            | (cases r with
               | fault => exact absurd rfl sane
               | need => trivial
               | ok b => exact absurd (known b rfl).2 here)
    cases k : sInside c x y z with
    | fault => exact absurd k (inside_fault sat)
    | need w => exact go (.need w) nofun nofun
    | ok b =>
      have means := inside_sound sat k
      cases b with
      | true => exact go (.ok true) (fun b e => by cases e; exact ⟨rfl, means.mp rfl⟩) nofun
      | false =>
        rw [rest_out fun e => by cases means.mpr e]
        exact later

theorem span_agrees {all} {f : V → Res V} {g : Sv → Sr} {x y : Atom} {w inc} {b : Int} (sat : c.Sat ρ)
    (h : ∀ s, Agrees (Sv.inst ρ) (f (s.inst ρ)) (g s)) (last : y.eval ρ = if inc then b else b - 1) :
    Agrees (Sv.inst ρ) ((elements (rangeSet (x.eval ρ) b inc)).bind (quant all f)) (sSpan c all g x y w) := by
  unfold sSpan
  dsimp only
  split
  · rename_i m k hm hk
    split
    · rename_i few
      have low := overTerms_sound sat hm
      have high := overTerms_sound sat hk
      have neg : (x.scale (-1)).eval ρ = - x.eval ρ := by rw [scale_eval]; omega
      simp only [Atom.eval] at neg
      have hy : y.eval ρ = y.k + tsum ρ y.ts := rfl
      have hx : x.eval ρ = x.k + tsum ρ x.ts := rfl
      have few := Nat.le_of_ble_eq_true few
      generalize lo : -((x.scale (-1)).k + m) = z at few ⊢
      have size : ((if inc then b + 1 else b) - x.eval ρ).toNat = (y.eval ρ + 1 - x.eval ρ).toNat := by
        rw [last]; cases inc <;> simp <;> omega
      have all_ : rangeSet (x.eval ρ) b inc = .ok (.list (rest (x.eval ρ) (y.eval ρ) z)) := by
        unfold rangeSet rest
        rw [range_ints, size, show max z (x.eval ρ) = x.eval ρ by omega]
      rw [all_]
      exact spanned_agrees sat h (by simp only [Int.ofNat_eq_natCast]; omega)
    · trivial
  · trivial

/-- An operator has the operands that a tuple of the same arguments has. -/
def Operands (ev : List V → Core → Res V) : Prop := ∀ env op args t us, ev env (.con 0 args) = .ok (.con t us) →
  ev env (.op op args) = apply op us

theorem interp_operands {p} : ∀ {n}, Operands (interp p n).ev
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, env, op, args, t, us, h => by
    change (evals ((interp p n).ev env) args).bind (fun vs => .ok (V.con 0 vs)) = _ at h
    change (evals ((interp p n).ev env) args).bind (apply op) = _
    cases e : evals ((interp p n).ev env) args with
    | ok vs => rw [e] at h; cases h; rfl
    | fault => rw [e] at h; cases h
    | gap => rw [e] at h; cases h

/-- Insertion changes the head only if the new value is strictly smaller. -/
theorem least_agrees (sat : c.Sat ρ) : ∀ {ss},
    Agrees (Sv.inst ρ) (orFault (toSet (insts ρ ss)).head?) (sLeast c ss)
  | [] => rfl
  | [_] => rfl
  | s :: t :: ss => by
    have tail := least_agrees sat (ss := t :: ss)
    rw [insts, toSet]
    unfold sLeast
    cases k : sLeast c (t :: ss) with
    | need => trivial
    | fault =>
      rw [k] at tail
      cases e : toSet (insts ρ (t :: ss)) with
      | nil =>
        have h := mem_toSet.mpr (show t.inst ρ ∈ insts ρ (t :: ss) from List.mem_cons_self)
        rw [e] at h
        cases h
      | cons => rw [e] at tail; cases tail
    | ok best =>
      rw [k] at tail
      cases e : toSet (insts ρ (t :: ss)) with
      | nil => rw [e] at tail; cases tail
      | cons v vs =>
        rw [e] at tail
        have eq : v = best.inst ρ := Res.ok.inj tail
        subst v
        simp only [Sx.bind]
        split
        · rename_i x y hx hy
          have lt := lt_agrees (a := x) (b := y) sat
          cases h : c.lt x y with
          | need => trivial
          | fault => rw [h] at lt; cases lt
          | ok b =>
            rw [h] at lt
            have hb : ilt (x.eval ρ) (y.eval ρ) = b := Res.ok.inj lt
            subst b
            simp only [Agrees, insert, form_sound sat hx, form_sound sat hy, V.cmp]
            cases cmp : icmp (x.eval ρ) (y.eval ρ) <;>
              simp [ilt, cmp, orFault, form_sound sat hx, form_sound sat hy]
        · exact undecided_agrees

private theorem insert_ne_nil (u : V) : ∀ xs, insert u xs ≠ []
  | [] => by simp [insert]
  | x :: xs => by
    unfold insert
    cases V.cmp u x <;> simp

private theorem ascending_getLast?_mem : ∀ {xs : List V} {v : V}, xs.getLast? = some v → v ∈ xs
  | [], _, h => by cases h
  | [_], _, h => by cases h; exact List.mem_cons_self
  | _ :: y :: ys, v, h => by
    simp only [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem _ (ascending_getLast?_mem h)

/-- Insertion changes the last element only if the new value is strictly greater. -/
private theorem insert_getLast? (u : V) : ∀ {xs : List V} {v : V}, Ascending xs → xs.getLast? = some v →
    (insert u xs).getLast? = some (match V.cmp v u with | .lt => u | _ => v)
  | [], _, _, h => by cases h
  | [w], _, _, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    unfold insert
    have sw := cmp_swap u w
    cases c1 : V.cmp u w with
    | lt => rw [c1] at sw; rw [← sw]; rfl
    | eq => rw [c1] at sw; rw [← sw]; rfl
    | gt => rw [c1] at sw; rw [← sw]; rfl
  | w :: x :: xs, v, asc, h => by
    simp only [List.getLast?_cons_cons] at h
    have hv : v ∈ x :: xs := ascending_getLast?_mem h
    have wv : V.cmp w v = .lt := asc.1 v hv
    have ih := insert_getLast? u asc.2 h
    unfold insert
    cases c1 : V.cmp u w with
    | lt =>
      have uv : V.cmp u v = .lt := cmp_trans c1 wv
      have vu : V.cmp v u = .gt := by rw [← cmp_swap u v, uv]; rfl
      simp [vu, h]
    | eq =>
      cases cmp_eq.mp c1
      have vu : V.cmp v u = .gt := by rw [← cmp_swap u v, wv]; rfl
      simp [vu, h]
    | gt =>
      cases e : insert u (x :: xs) with
      | nil => exact absurd e (insert_ne_nil u (x :: xs))
      | cons y ys =>
        rw [List.getLast?_cons_cons, ← e]
        exact ih

theorem greatest_agrees (sat : c.Sat ρ) : ∀ {ss},
    Agrees (Sv.inst ρ) (orFault (toSet (insts ρ ss)).getLast?) (sGreatest c ss)
  | [] => rfl
  | [_] => rfl
  | s :: t :: ss => by
    have tail := greatest_agrees sat (ss := t :: ss)
    have asc := toSet_ascending (insts ρ (t :: ss))
    rw [insts, toSet]
    unfold sGreatest
    cases k : sGreatest c (t :: ss) with
    | need => trivial
    | fault =>
      rw [k] at tail
      cases e : (toSet (insts ρ (t :: ss))).getLast? with
      | none =>
        have h := mem_toSet.mpr (show t.inst ρ ∈ insts ρ (t :: ss) from List.mem_cons_self)
        cases l : toSet (insts ρ (t :: ss)) with
        | nil => rw [l] at h; cases h
        | cons _ _ => rw [l, List.getLast?_cons] at e; cases e
      | some _ => rw [e] at tail; cases tail
    | ok best =>
      rw [k] at tail
      cases e : (toSet (insts ρ (t :: ss))).getLast? with
      | none => rw [e] at tail; cases tail
      | some v =>
        rw [e] at tail
        have eq : v = best.inst ρ := Res.ok.inj tail
        subst v
        simp only [Sx.bind]
        split
        · rename_i x y hx hy
          have lt := lt_agrees (a := y) (b := x) sat
          cases h : c.lt y x with
          | need => trivial
          | fault => rw [h] at lt; cases lt
          | ok b =>
            rw [h] at lt
            have hb : ilt (y.eval ρ) (x.eval ρ) = b := Res.ok.inj lt
            subst b
            rw [insert_getLast? (s.inst ρ) asc e]
            simp only [Agrees, form_sound sat hx, form_sound sat hy, V.cmp]
            cases cmp : icmp (y.eval ρ) (x.eval ρ) <;>
              simp [ilt, cmp, orFault, form_sound sat hx, form_sound sat hy]
        · exact undecided_agrees

private theorem list_same_nil (xs : List V) : (V.list xs).same (.list []) = xs.isEmpty := by
  cases xs <;> rfl

private theorem nil_same_list (xs : List V) : (V.list []).same (.list xs) = xs.isEmpty := by
  cases xs <;> rfl

theorem operator_agrees {f : List V → Core → Res V} {g : List Sv → Core → Sr} {env o args} (sat : c.Sat ρ)
    (h : ∀ env e, Agrees (Sv.inst ρ) (f (insts ρ env) e) (g env e)) (ops : Operands f) :
    Agrees (Sv.inst ρ) ((evals (f (insts ρ env)) args).bind (apply o)) (sOperator c (g env) o args) := by
  unfold sOperator
  split
  · split
    · rename_i es _
      split <;> try trivial
      rename_i t s k
      split
      · rename_i ss hs
        have tuple := h env (.con 0 es)
        rw [k] at tuple
        have set := ops _ .toSet _ _ _ tuple
        simp only [insts, elems_sound sat hs, apply, opList] at set
        simp only [evals, set, Res.bind, apply, opList]
        exact least_agrees sat
      · trivial
    · rename_i es _
      split <;> try trivial
      rename_i t s k
      split
      · rename_i ss hs
        have tuple := h env (.con 0 es)
        rw [k] at tuple
        have set := ops _ .toSet _ _ _ tuple
        simp only [insts, elems_sound sat hs, apply, opList] at set
        simp only [evals, set, Res.bind, apply, opList]
        exact greatest_agrees sat
      · trivial
    · rename_i a b _
      split <;> try trivial
      rename_i t sa sb k
      have tuple := h env (.con 0 [a, b])
      rw [k] at tuple
      have inter := ops _ .inter _ _ _ tuple
      simp only [insts, apply, opLists] at inter
      have dj := disjoint_agrees (a := sa) (b := sb) sat
      cases d : sDisjoint c sa sb with
      | need => trivial
      | fault =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj <;> cases dj
      | ok r =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj inter
        all_goals try cases dj
        simp only [evals, inter, Res.bind, apply, opList, Sx.bind, Agrees, bool, Sv.inst]; rfl
    · rename_i a b _
      split <;> try trivial
      rename_i t sa sb k0 k
      have empty := h env (.lit (.list []))
      rw [k0] at empty
      have tuple := h env (.con 0 [a, b])
      rw [k] at tuple
      have inter := ops _ .inter _ _ _ tuple
      simp only [insts, apply, opLists] at inter
      have dj := disjoint_agrees (a := sa) (b := sb) sat
      cases d : sDisjoint c sa sb with
      | need => trivial
      | fault =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj <;> cases dj
      | ok r =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj inter
        all_goals try cases dj
        simp only [evals, inter, show f (insts ρ env) (.lit (.list [])) = .ok (.list []) from empty,
          Res.bind, apply, opTwo, list_same_nil, Sx.bind, Agrees, bool, Sv.inst]; rfl
    · rename_i a b _
      split <;> try trivial
      rename_i t sa sb k0 k
      have empty := h env (.lit (.list []))
      rw [k0] at empty
      have tuple := h env (.con 0 [a, b])
      rw [k] at tuple
      have inter := ops _ .inter _ _ _ tuple
      simp only [insts, apply, opLists] at inter
      have dj := disjoint_agrees (a := sa) (b := sb) sat
      cases d : sDisjoint c sa sb with
      | need => trivial
      | fault =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj <;> cases dj
      | ok r =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj inter
        all_goals try cases dj
        simp only [evals, inter, show f (insts ρ env) (.lit (.list [])) = .ok (.list []) from empty,
          Res.bind, apply, opTwo, nil_same_list, Sx.bind, Agrees, bool, Sv.inst]; rfl
    · rename_i a b _
      split <;> try trivial
      rename_i t sa sb k0 k
      have empty := h env (.lit (.list []))
      rw [k0] at empty
      have tuple := h env (.con 0 [a, b])
      rw [k] at tuple
      have inter := ops _ .inter _ _ _ tuple
      simp only [insts, apply, opLists] at inter
      have dj := disjoint_agrees (a := sa) (b := sb) sat
      cases d : sDisjoint c sa sb with
      | need => trivial
      | fault =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj <;> cases dj
      | ok r =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj inter
        all_goals try cases dj
        simp only [evals, inter, show f (insts ρ env) (.lit (.list [])) = .ok (.list []) from empty,
          Res.bind, apply, opTwo, list_same_nil, Sx.bind, Agrees, bool, Sv.inst]; rfl
    · rename_i a b _
      split <;> try trivial
      rename_i t sa sb k0 k
      have empty := h env (.lit (.list []))
      rw [k0] at empty
      have tuple := h env (.con 0 [a, b])
      rw [k] at tuple
      have inter := ops _ .inter _ _ _ tuple
      simp only [insts, apply, opLists] at inter
      have dj := disjoint_agrees (a := sa) (b := sb) sat
      cases d : sDisjoint c sa sb with
      | need => trivial
      | fault =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj <;> cases dj
      | ok r =>
        rw [d] at dj
        cases ha : sa.inst ρ <;> cases hb : sb.inst ρ <;> rw [ha, hb] at dj inter
        all_goals try cases dj
        simp only [evals, inter, show f (insts ρ env) (.lit (.list [])) = .ok (.list []) from empty,
          Res.bind, apply, opTwo, nil_same_list, Sx.bind, Agrees, bool, Sv.inst]; rfl
    · trivial
  · exact (evals_agrees (h env)).bind fun _ => apply_agrees sat

theorem quant_pick {all : Bool} {f : V → Res V} : ∀ {bs vs},
    quant all f vs = .ok (.bool all) → quant all f (pickOf bs vs) = .ok (.bool all)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: bs, v :: vs, h => by
    have both : f v = .ok (.bool all) ∧ quant all f vs = .ok (.bool all) := by
      unfold quant at h
      split at h <;> try contradiction
      rename_i a e
      cases all <;> cases a <;> first | exact ⟨e, h⟩ | cases h
    have rest := quant_pick (bs := bs) both.2
    cases b
    · exact rest
    · rw [pickOf, ite_eq_left rfl, quant, both.1]
      cases all <;> exact rest

theorem pickQuant_agrees {all r s w} {f : V → Res V} {g : Sv → Sr} (sat : c.Sat ρ)
    (dom : Agrees (Sv.inst ρ) r s) (body : ∀ x, Agrees (Sv.inst ρ) (f (x.inst ρ)) (g x)) :
    Agrees (Sv.inst ρ) ((elements r).bind (quant all f)) (sPickQuant c all g w s) := by
  unfold sPickQuant
  split
  · rename_i gs xs
    have full := quant_agrees (all := all) sat body (ss := xs)
    split <;> try trivial
    rename_i b e
    split <;> try trivial
    rename_i eq
    subst b
    rw [e] at full
    rw [show r = _ from dom, Sv.inst]
    exact quant_pick (all := all) (f := f) (vs := insts ρ xs) (bs := gs.map (Bit.inst ρ)) full
  · trivial

theorem over_agrees {all} {f : List V → Core → Res V} {g : List Sv → Core → Sr} {env d b} (sat : c.Sat ρ)
    (h : ∀ env e, Agrees (Sv.inst ρ) (f (insts ρ env) e) (g env e)) (range : Operands f) :
    Agrees (Sv.inst ρ) ((elements (f (insts ρ env) d)).bind (quant all fun v => f (v :: insts ρ env) b))
      (sOver c all g env d b) := by
  have dom := elements_agrees sat (h env d)
  have body : ∀ s : Sv, Agrees (Sv.inst ρ) (f (s.inst ρ :: insts ρ env) b) (g (s :: env) b) := fun s => h (s :: env) b
  simp only [sOver]
  cases e : sElements c (g env d) with
  | ok ss => rw [e] at dom; rw [show elements _ = _ from dom]; exact quant_agrees sat body
  | fault => rw [e] at dom; rw [show elements _ = _ from dom]; exact rfl
  | need w =>
    dsimp only
    split
    · rename_i x y ends
      unfold sEnds at ends
      split at ends <;> try contradiction
      rename_i inc args
      split at ends <;> try contradiction
      rename_i t a b' k
      split at ends <;> try contradiction
      rename_i u v hu hv
      split at ends <;> cases ends
      have pair := h env (.con 0 args)
      rw [k] at pair
      have pair := range _ (.range inc) _ _ _ pair
      simp only [insts, form_sound sat hu, form_sound sat hv, apply, opInts] at pair
      rw [pair]
      refine span_agrees sat body ?_
      cases inc
      · simp only [Bool.false_eq_true, ite_false, sub_eval, const_eval]
      · rfl
    · exact pickQuant_agrees sat (h env d) body

theorem choose_agrees {f : V → Res V} {g : Sv → Sr} (sat : c.Sat ρ)
    (h : ∀ s, Agrees (Sv.inst ρ) (f (s.inst ρ)) (g s)) :
    ∀ {ss}, Agrees (Sv.inst ρ) (first f (insts ρ ss)) (sChoose c g ss)
  | [] => rfl
  | s :: ss => by
    have one := truth_cases sat (h s)
    have rest := choose_agrees sat h (ss := ss)
    unfold sChoose
    simp only [insts, first]
    rw [bind_assoc]
    cases e : (g s).bind (Sv.truth c) with
    | ok b =>
      rw [e] at one
      simp only [one, Sx.bind]
      cases b <;> first | exact rest | exact rfl
    | fault => rw [e] at one; simp only [one]; exact rfl
    | need => trivial

theorem elements_ok {r : Res V} {vs} (h : elements r = .ok vs) : r = .ok (.list vs) := by
  unfold elements at h
  split at h <;> cases h
  rfl

theorem elements_fault {r : Res V} (h : elements r = .fault) : r = .fault := by
  unfold elements at h
  split at h <;> first | rfl | cases h

theorem items_agrees {r s} (sat : c.Sat ρ) (h : Agrees (Sv.inst ρ) r s) :
    Agrees (there ρ) (elements r) (sItems c s) := by
  cases s with
  | ok a =>
    rw [show r = _ from h]
    simp only [sItems, Sx.bind]
    split
    · rename_i e; rw [items_sound sat e]; exact rfl
    · exact undecided_agrees
  | fault => rw [show r = _ from h]; exact rfl
  | need => trivial

theorem bitFor_sound {i f b} (sat : c.Sat ρ) (h : c.bitFor i f = some b) : b.inst ρ = f (ρ i) := by
  unfold Cube.bitFor at h
  split at h
  · rename_i e
    split at h <;> cases h
    rename_i k
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
    rw [Bit.inst, show ρ i = _ from sat.1 i _ e]
    cases mem (ρ _) _
    · exact k.2.symm
    · exact k.1.symm
  · rename_i us k
    split at h
    · rename_i e
      cases h
      rw [Bit.inst, markOf_sound sat e]
      refine bool_ext ?_
      simp only [isYes, mem_iff, List.mem_filter]
      exact and_iff_right (sat.1 i _ k)
    · split at h <;> cases h
      rename_i all
      simp only [List.all_eq_true, Bool.and_eq_true] at all
      exact beqBool_iff.mp (all _ (sat.1 i _ k)).2
  · cases h

/-- The rows are what the body gives, each where the cell has its value. -/
theorem rows_sound {r : Res V} {f : Cube → Sr} {v} (h : ∀ d, d.Sat ρ → Agrees (Sv.inst ρ) r (f d)) :
    ∀ {ds rs}, rows f ds = some rs → (∀ d, (v, d) ∈ ds → d.Sat ρ) →
      (∀ us, (v, us) ∈ rs → elements r = .ok us) ∧ ∀ d, (v, d) ∈ ds → ∃ us, (v, us) ∈ rs
  | [], _, e, _ => by cases e; exact ⟨nofun, nofun⟩
  | (w, d) :: ds, _, e, sat => by
    unfold rows at e
    split at e <;> try contradiction
    rename_i ss rs k k'
    split at e <;> cases e
    rename_i us l
    obtain ⟨all, some_⟩ := rows_sound h k' fun d m => sat d (List.mem_cons_of_mem _ m)
    constructor
    · intro vs m
      rcases List.mem_cons.mp m with m | m
      · cases m
        have ok := sat d List.mem_cons_self
        have := elements_agrees ok (h d ok)
        rw [k] at this
        rw [show elements r = _ from this, knowns_sound ok l]
      · exact all vs m
    · intro d' m
      rcases List.mem_cons.mp m with m | m
      · cases m; exact ⟨us, List.mem_cons_self⟩
      · obtain ⟨us, m⟩ := some_ d' m
        exact ⟨us, List.mem_cons_of_mem _ m⟩

theorem table_agrees {r : Res V} {f : Cube → Sr} {i} (sat : c.Sat ρ)
    (h : ∀ d, d.Sat ρ → Agrees (Sv.inst ρ) r (f d)) : Agrees (there ρ) (elements r) (sTable c f i) := by
  unfold sTable
  split
  · rename_i ds e
    split
    · rename_i rs k
      obtain ⟨all, some_⟩ := rows_sound h k fun d m => casesOf_sat sat e m
      obtain ⟨d, m⟩ := casesOf_has sat e
      obtain ⟨us, m⟩ := some_ d m
      have now := all us m
      split
      · rename_i u _
        split
        · rename_i one
          have shape := List.all_eq_true.mp one _ m
          dsimp only at shape ⊢
          split
          · rename_i b l
            have b' := bitFor_sound sat l
            rw [now]
            simp only [Agrees, there, b', Sv.inst]
            split at shape
            · have out : mem (ρ i) ((rs.filter fun r => !r.2.isEmpty).map (·.1)) = false := by
                refine Bool.eq_false_iff.mpr fun y => ?_
                obtain ⟨⟨w, vs⟩, q, e⟩ := List.mem_map.mp (mem_iff.mp y)
                obtain ⟨q, ne⟩ := List.mem_filter.mp q
                cases e
                rw [now] at all
                cases all vs q
                cases ne
              rw [out]; rfl
            · have in_ : mem (ρ i) ((rs.filter fun r => !r.2.isEmpty).map (·.1)) = true :=
                mem_iff.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨m, rfl⟩, rfl⟩)
              rw [in_, same_iff.mp shape]; rfl
            · cases shape
          · trivial
        · trivial
      · rename_i none_
        have := List.findSome?_eq_none_iff.mp none_ _ m
        cases us with
        | nil => exact now
        | cons => cases this
    · trivial
  · trivial

theorem open_agrees {r : Res V} {f : Cube → Sr} {g : Bit} (sat : c.Sat ρ)
    (h : ∀ d, d.Sat ρ → Agrees (Sv.inst ρ) r (f d)) :
    Agrees (there ρ) (if g.inst ρ then elements r else .ok []) (sOpen c f g) := by
  have own := elements_agrees sat (h c sat)
  have open_ : ∀ g : Bit, Agrees (there ρ) (if g.inst ρ then elements r else .ok []) (match sElements c (f c) with
      | .ok xs => .ok (xs.map fun x => (g, x))
      | .fault => Bit.ask c g
      | .need w => .need w) := fun g => by
    cases e : sElements c (f c) with
    | ok xs =>
      rw [e] at own
      rw [show elements r = _ from own]
      simp only [Agrees, there_with]
      split <;> rfl
    | fault => exact ask_agrees
    | need => trivial
  cases g with
  | cell i => exact open_ (.cell i)
  | any is => exact open_ (.any is)
  | lit b =>
    cases b with
    | false => exact rfl
    | true =>
      simp only [sOpen, Bit.inst, ite_true]
      split
      · rename_i e
        rw [e] at own
        rw [show elements r = _ from own, Agrees, there_with]; rfl
      · rename_i e; rw [e] at own; exact own
      · exact table_agrees sat h
      · trivial

/-- What `sTest` says of a term. -/
def Splits (ρ : Nat → V) (r : Res V) (q : Option (Bit × List Sv)) : Prop :=
  ∀ b ss, q = some (b, ss) → elements r = .ok (if b.inst ρ then insts ρ ss else [])

theorem row_agrees {r : Res V} {f : Cube → Sr} {q} {g : Bit} (sat : c.Sat ρ)
    (h : ∀ d, d.Sat ρ → Agrees (Sv.inst ρ) r (f d)) (t : Splits ρ r q) :
    Agrees (there ρ) (if g.inst ρ then elements r else .ok []) (sRow c f q g) := by
  unfold sRow
  cases q with
  | none => exact open_agrees sat h
  | some q =>
    obtain ⟨b, ss⟩ := q
    have own := t b ss rfl
    have none_ : (if g.inst ρ then elements r else .ok []) = .ok [] ∨ b ≠ .lit false := by
      by_cases k : b = .lit false
      · subst k
        rw [own]
        simp only [Bit.inst, Bool.false_eq_true, ite_false, ite_self, true_or]
      · exact .inr k
    -- One of the two bits is `true`, so the other one decides.
    have left : ∀ g, Agrees (there ρ) (if g.inst ρ then elements r else .ok []) (.ok (ss.map fun s => (g, s))) ∨
        b ≠ .lit true := fun g => by
      by_cases k : b = .lit true
      · subst k
        have own : elements r = .ok (insts ρ ss) := own
        rw [own]
        refine .inl ?_
        simp only [Agrees, there_with]
        generalize g.inst ρ = y
        cases y <;> rfl
      · exact .inr k
    have right : Agrees (there ρ) (elements r) (.ok (ss.map fun s => (b, s))) := by
      rw [own]
      simp only [Agrees, there_with]
    cases g with
    | lit y =>
      cases y with
      | false => cases b <;> exact rfl
      | true => cases b with
        | lit z => cases z with
          | false => exact none_.resolve_right (fun k => k rfl)
          | true => exact right
        | cell => exact right
        | any => exact right
    | cell i => cases b with
      | lit z => cases z with
        | false => exact none_.resolve_right (fun k => k rfl)
        | true => exact (left (.cell i)).resolve_right (fun k => k rfl)
      | cell => exact open_agrees sat h
      | any => exact open_agrees sat h
    | any is => cases b with
      | lit z => cases z with
        | false => exact none_.resolve_right (fun k => k rfl)
        | true => exact (left (.any is)).resolve_right (fun k => k rfl)
      | cell => exact open_agrees sat h
      | any => exact open_agrees sat h

theorem bit_sound {s : Sv} {b} (sat : c.Sat ρ) (h : s.bit c = some b) : s.inst ρ = .bool (b.inst ρ) := by
  unfold Sv.bit at h
  split at h
  · rename_i e; cases h; exact known_sound sat e
  · cases h
  · split at h
    · rename_i i e
      split at h <;> cases h
      rename_i k
      rw [← head_inst (s := s) sat, e]
      exact bit_sv sat k
    · cases h

theorem gather_agrees {f : V → Res V} {g : Cube → Sv → Sr} {t} (sat : c.Sat ρ)
    (h : ∀ d s, d.Sat ρ → Agrees (Sv.inst ρ) (f (s.inst ρ)) (g d s)) (q : ∀ s, Splits ρ (f (s.inst ρ)) (t s)) :
    ∀ {xs}, Agrees (there ρ) (gather f (there ρ xs)) (sGather c g t xs)
  | [] => rfl
  | x :: xs => by
    have one := row_agrees (g := x.1) sat (fun d ok => h d x.2 ok) (q x.2)
    have rest := gather_agrees sat h q (xs := xs)
    unfold sGather
    simp only [there]
    cases e : sRow c (fun d => g d x.2) (t x.2) x.1 with
    | ok a =>
      rw [e] at one
      cases k : sGather c g t xs with
      | ok ys =>
        rw [k] at rest
        simp only [Sx.bind, Agrees, there_append]
        split
        · rename_i y
          simp only [y, ite_true] at one
          simp only [gather, elements_ok one, show gather f _ = _ from rest]
        · rename_i y
          simp only [y] at one
          rw [← Res.ok.inj one]
          exact rest
      | fault =>
        rw [k] at rest
        simp only [Sx.bind, Agrees]
        split
        · rename_i y
          simp only [y, ite_true] at one
          simp only [gather, elements_ok one, show gather f _ = _ from rest]
        · exact rest
      | need => trivial
    | fault =>
      rw [e] at one
      simp only [Sx.bind, Agrees]
      split
      · rename_i y
        simp only [y, ite_true] at one
        simp only [gather, elements_fault one]
      · rename_i y
        simp only [y] at one
        cases one
    | need => trivial

/-- What a selected arm runs in. -/
def armOf {β} (ρ : Nat → V) : Option (List Sv × β) → Option (List V × β) :=
  Option.map fun (env, b) => (insts ρ env, b)

theorem select_agrees {β} {f : List V → Core → Res V} {g : List Sv → Core → Sr} (sat : c.Sat ρ)
    (h : ∀ env e, Agrees (Sv.inst ρ) (f (insts ρ env) e) (g env e)) {s env} :
    ∀ {arms : List (Pat × Option Core × β)},
      Agrees (armOf ρ) (select f (s.inst ρ) (insts ρ env) arms) (sSelect c g s env arms)
  | [] => rfl
  | (p, q, b) :: rest => by
    have one := matches_agrees (n := patDepth) (p := p) (s := s) (env := env) sat
    have more := select_agrees sat h (s := s) (env := env) (arms := rest)
    unfold sSelect select
    cases e : sMatches c patDepth p s env with
    | ok r =>
      rw [e] at one
      rw [Res.ok.inj one]
      cases r with
      | none => exact more
      | some env' =>
        cases q with
        | none => exact rfl
        | some q =>
          have two := truth_cases sat (h env' q)
          simp only [Sx.bind, envOf, Option.map_some]
          change Agrees _ _ ((g env' q).bind _)
          simp only [← Sx.bind.eq_def]
          rw [bind_assoc]
          cases e : (g env' q).bind (Sv.truth c) with
          | ok b =>
            rw [e] at two
            simp only [two, Sx.bind]
            cases b <;> first | exact more | exact rfl
          | fault => rw [e] at two; simp only [two]; exact rfl
          | need => trivial
    | fault => rw [e] at one; cases one
    | need => trivial

theorem frame_insts : ∀ {ss env}, frame (insts ρ ss) (insts ρ env) = insts ρ (sFrame ss env)
  | [], _ => rfl
  | s :: ss, env => frame_insts (ss := ss) (env := s :: env)

/-! ### Runs -/

def AgreesRun (ρ : Nat → V) (r : Run) : Srun → Prop
  | .done ss f => r = .done (insts ρ ss) f
  | .need _ => True

theorem join_agrees {a b x y} (h : AgreesRun ρ a x) (k : AgreesRun ρ b y) :
    AgreesRun ρ (a.join b) (x.join y) := by
  cases x <;> cases y <;> try trivial
  rw [show a = _ from h, show b = _ from k]
  simp only [Run.join, Srun.join, AgreesRun, insts_append]

theorem runs_agrees {α β} {i : α → β} {f : β → Run} {g : α → Srun}
    (h : ∀ a, AgreesRun ρ (f (i a)) (g a)) : ∀ {as}, AgreesRun ρ (runs f (as.map i)) (sRuns g as)
  | [] => rfl
  | x :: _ => join_agrees (h x) (runs_agrees h)

theorem after_agrees {α β} {i : α → β} {r : Res β} {s : Sx α} {k : β → Run} {k' : α → Srun}
    (h : Agrees i r s) (hk : ∀ a, AgreesRun ρ (k (i a)) (k' a)) :
    AgreesRun ρ (Run.after r k) (Srun.after s k') := by
  cases s with
  | ok a => rw [show r = _ from h]; exact hk a
  | fault => rw [show r = _ from h]; exact rfl
  | need => trivial

theorem ite_agrees {α β} {R : β → α → Prop} {r s} {yes no : Unit → β} {yes' no' : Unit → α}
    {fault : β} {fault' : α} {gap need} (sat : c.Sat ρ) (h : Agrees (Sv.inst ρ) r s)
    (hy : R (yes ()) (yes' ())) (hn : R (no ()) (no' ())) (hf : R fault fault')
    (hg : ∀ b w, R b (need w)) : R (onBool r yes no fault gap) (sIte c s yes' no' fault' need) := by
  have one := truth_cases sat h
  unfold sIte
  cases e : s.bind (Sv.truth c) with
  | ok b => rw [e] at one; simp only at one; subst one; cases b <;> assumption
  | fault => rw [e] at one; simp only at one; subst one; exact hf
  | need => exact hg _ _

/-! ### The evaluator -/

structure Mirror (ρ : Nat → V) (I : Interp) (J : Sinterp) : Prop where
  ev : ∀ env e, Agrees (Sv.inst ρ) (I.ev (insts ρ env) e) (J.ev env e)
  rn : ∀ env a, AgreesRun ρ (I.rn (insts ρ env) a) (J.rn env a)
  test : ∀ env e, Splits ρ (I.ev (insts ρ env) e) (J.test env e)

theorem evalStep_agrees {p I J} {K : Cube → List Sv → Core → Sr} (sat : c.Sat ρ) (h : Mirror ρ I J) (range : Operands I.ev)
    (other : ∀ d, d.Sat ρ → ∀ env e, Agrees (Sv.inst ρ) (I.ev (insts ρ env) e) (K d env e)) (env : List Sv) (e : Core) :
    Agrees (Sv.inst ρ) (evalStep p I (insts ρ env) e) (sevStep p c J K env e) := by
  cases e with
  | lit => exact rfl
  | var i =>
    simp only [evalStep, evLocal, sevStep, sLocal, insts_nth]
    cases nth env i <;> first | exact rfl | trivial
  | op => exact operator_agrees sat h.ev range
  | con => exact (evals_agrees (h.ev env)).bind fun _ => rfl
  | list => exact (evals_agrees (h.ev env)).bind fun _ => rfl
  | ite =>
    simp only [evalStep, sevStep]
    refine ite_agrees (R := Agrees (Sv.inst ρ)) sat (h.ev _ _) ?_ ?_ ?_ ?_
    · exact h.ev _ _
    · exact h.ev _ _
    · exact rfl
    · exact fun _ _ => trivial
  | let_ => exact (h.ev _ _).bind fun s => h.ev (s :: env) _
  | call f args =>
    refine (evals_agrees (h.ev env)).bind fun ss => ?_
    cases nth p.funcs f with
    | none => trivial
    | some b => rw [show ([] : List V) = insts ρ [] from rfl, frame_insts]; exact h.ev _ _
  | all => exact over_agrees sat h.ev range
  | exists_ => exact over_agrees sat h.ev range
  | choose => exact (elements_agrees sat (h.ev _ _)).bind fun _ =>
      choose_agrees sat fun s => h.ev (s :: env) _
  | collect => exact (items_agrees sat (h.ev _ _)).bind fun _ =>
      (gather_agrees sat (fun d s ok => other d ok (s :: env) _) fun s => h.test (s :: env) _).bind fun _ => congrArg Res.ok itemsSv_inst.symm
  | match_ =>
    refine (h.ev _ _).bind fun s => (select_agrees sat h.ev).bind fun r => ?_
    cases r with
    | none => trivial
    | some x => exact h.ev _ _
  | store => exact (h.ev _ _).bind fun s => (natural_agrees sat).bind fun _ => rfl
  | enabled a =>
    have := h.rn env a
    simp only [evalStep, sevStep]
    cases e : J.rn env a with
    | need => trivial
    | done ss f =>
      rw [e] at this
      rw [show I.rn _ a = _ from this]
      cases f with
      | true => trivial
      | false => cases ss <;> exact rfl
  | unused => trivial

theorem runStep_agrees {p I J} (sat : c.Sat ρ) (h : Mirror ρ I J) (env : List Sv) (a : Act) :
    AgreesRun ρ (runStep p I (insts ρ env) a) (srnStep p c J env a) := by
  cases a with
  | ret => exact after_agrees (h.ev _ _) fun _ => rfl
  | require =>
    simp only [runStep, srnStep]
    refine ite_agrees (R := AgreesRun ρ) sat (h.ev _ _) ?_ ?_ ?_ ?_
    · exact h.rn _ _
    · exact rfl
    · exact rfl
    · exact fun _ _ => trivial
  | let_ => exact after_agrees (h.ev _ _) fun s => h.rn (s :: env) _
  | ite =>
    simp only [runStep, srnStep]
    refine ite_agrees (R := AgreesRun ρ) sat (h.ev _ _) ?_ ?_ ?_ ?_
    · exact h.rn _ _
    · exact h.rn _ _
    · exact rfl
    · exact fun _ _ => trivial
  | any d a =>
    refine after_agrees (elements_agrees sat (h.ev _ _)) fun ss => ?_
    rw [insts_map (xs := ss)]
    exact runs_agrees (i := Sv.inst ρ) (f := fun v => I.rn (v :: insts ρ env) a)
      (g := fun s => J.rn (s :: env) a) fun s => h.rn (s :: env) a
  | arms as =>
    have := runs_agrees (i := id) (f := I.rn (insts ρ env)) (g := J.rn env) (as := as) fun a => h.rn env a
    rwa [List.map_id] at this
  | call f args =>
    refine after_agrees (evals_agrees (h.ev env)) fun ss => ?_
    cases nth p.acts f with
    | none => trivial
    | some b => rw [show ([] : List V) = insts ρ [] from rfl, frame_insts]; exact h.rn _ _
  | bind a b =>
    have := h.rn env a
    simp only [runStep, srnStep]
    cases e : J.rn env a with
    | need => trivial
    | done ss f =>
      rw [e] at this
      rw [show I.rn _ a = _ from this]
      refine join_agrees rfl ?_
      rw [insts_map (xs := ss)]
      exact runs_agrees (i := Sv.inst ρ) (f := fun v => I.rn (v :: insts ρ env) b)
        (g := fun s => J.rn (s :: env) b) fun s => h.rn (s :: env) b
  | match_ part =>
    refine after_agrees (h.ev _ _) fun s => after_agrees (select_agrees sat h.ev) fun r => ?_
    cases r with
    | none => cases part <;> first | exact rfl | trivial
    | some x => exact h.rn _ _
  | unused => trivial

/-- With fuel for a condition there is fuel for a literal. -/
theorem lit_ev {p n env env' e v w} (h : (interp p n).ev env e = .ok v) : (interp p n).ev env' (.lit w) = .ok w := by
  cases n with
  | zero => cases h
  | succ => rfl

theorem test_splits {p n env e} (sat : c.Sat ρ) (h : Mirror ρ (interp p n) (sinterp p c n)) :
    Splits ρ (evalStep p (interp p n) (insts ρ env) e) (sTest c (sinterp p c n).ev env e) := by
  intro b ss k
  unfold sTest at k
  split at k <;> try contradiction
  rename_i g a
  have cond := h.ev env g
  have arm := elements_agrees sat (h.ev env a)
  split at k <;> try contradiction
  rename_i s e
  rw [e] at cond
  have cond : (interp p n).ev (insts ρ env) g = .ok (s.inst ρ) := cond
  have none_ : (interp p n).ev (insts ρ env) (.lit (.list [])) = .ok (.list []) := lit_ev cond
  split at k <;> try contradiction
  · rename_i f
    cases k
    simp only [evalStep, cond, bit_sound sat f, onBool, Bit.inst, none_, elements, Bool.false_eq_true, ite_false]
  · rename_i f
    split at k <;> cases k
    rename_i l
    rw [l] at arm
    simp only [evalStep, cond, bit_sound sat f]
    cases b.inst ρ
    · simp only [onBool, none_, elements, Bool.false_eq_true, ite_false]
    · exact arm

theorem mirrors {p} : ∀ n (c : Cube), c.Sat ρ → Mirror ρ (interp p n) (sinterp p c n)
  | 0, _, _ => ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => nofun⟩
  | n + 1, c, sat => ⟨evalStep_agrees sat (mirrors n c sat) interp_operands fun d ok => (mirrors n d ok).ev,
      runStep_agrees sat (mirrors n c sat), fun _ _ => test_splits sat (mirrors n c sat)⟩

theorem mirror {p} (sat : c.Sat ρ) (n) : Mirror ρ (interp p n) (sinterp p c n) := mirrors n c sat

theorem sev_agrees {p n env e} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (eval p n (env.map (Sv.inst ρ)) e) (sev p c n env e) := by
  rw [← insts_map]; exact (mirror sat n).ev env e

/-- A decided value is the value that `eval` gives, on every assignment of the cube. -/
theorem sev_ok {p n env e s} (sat : c.Sat ρ) (h : sev p c n env e = .ok s) :
    eval p n (env.map (Sv.inst ρ)) e = .ok (s.inst ρ) := by
  have := sev_agrees (p := p) (n := n) (env := env) (e := e) sat
  rwa [h] at this

/-- A decided fault is a fault. -/
theorem sev_fault {p n env e} (sat : c.Sat ρ) (h : sev p c n env e = .fault) :
    eval p n (env.map (Sv.inst ρ)) e = .fault := by
  have := sev_agrees (p := p) (n := n) (env := env) (e := e) sat
  rwa [h] at this

/-! ## More fuel -/

/-- `r'` is `r`, unless `r` is a gap. -/
def More {α} (r r' : Res α) : Prop := (∃ g, r = .gap g) ∨ r = r'
def MoreRun (r r' : Run) : Prop := (∃ g, r = .gap g) ∨ r = r'

theorem More.rfl' {α} {r : Res α} : More r r := .inr rfl
theorem MoreRun.rfl' {r : Run} : MoreRun r r := .inr rfl

theorem More.bind {α β} {r r' : Res α} {k k' : α → Res β} (h : More r r')
    (hk : ∀ a, More (k a) (k' a)) : More (r.bind k) (r'.bind k') := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · cases r with
    | ok a => exact hk a
    | _ => exact .inr rfl

theorem evals_more {f f' : Core → Res V} (h : ∀ e, More (f e) (f' e)) :
    ∀ {es}, More (evals f es) (evals f' es)
  | [] => .inr rfl
  | e :: es => by
    rw [evals_cons, evals_cons]
    exact (h e).bind fun _ => (evals_more h).bind fun _ => .rfl'

theorem elements_more {r r'} (h : More r r') : More (elements r) (elements r') := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · exact .inr rfl

theorem quant_more {all} {f f' : V → Res V} (h : ∀ v, More (f v) (f' v)) :
    ∀ {vs}, More (quant all f vs) (quant all f' vs)
  | [] => .inr rfl
  | v :: vs => by
    simp only [quant]
    rcases h v with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [← e]
      split
      · split <;> first | exact quant_more h | exact .rfl'
      all_goals exact .rfl'

theorem first_more {f f' : V → Res V} (h : ∀ v, More (f v) (f' v)) :
    ∀ {vs}, More (first f vs) (first f' vs)
  | [] => .inr rfl
  | v :: vs => by
    simp only [first]
    rcases h v with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [← e]
      split <;> first | exact .rfl' | exact first_more h

theorem gather_more {f f' : V → Res V} (h : ∀ v, More (f v) (f' v)) :
    ∀ {vs}, More (gather f vs) (gather f' vs)
  | [] => .inr rfl
  | v :: vs => by
    simp only [gather]
    rcases h v with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [← e]
      split
      · rcases gather_more h (vs := vs) with ⟨g, e⟩ | e
        · rw [e]; exact .inl ⟨g, rfl⟩
        · rw [← e]; exact .rfl'
      all_goals exact .rfl'

theorem select_more {β} {f f' : List V → Core → Res V} (h : ∀ env e, More (f env e) (f' env e))
    {v env} : ∀ {arms : List (Pat × Option Core × β)}, More (select f v env arms) (select f' v env arms)
  | [] => .inr rfl
  | (p, g, b) :: rest => by
    simp only [select]
    split
    · exact select_more h
    · split
      · exact .rfl'
      · rename_i env' _ _ q
        rcases h env' q with ⟨g, e⟩ | e
        · rw [e]; exact .inl ⟨g, rfl⟩
        · rw [← e]
          split <;> first | exact .rfl' | exact select_more h

theorem onBool_more {r r' : Res V} {yes no yes' no' : Unit → Res V} (h : More r r')
    (hy : More (yes ()) (yes' ())) (hn : More (no ()) (no' ())) :
    More (onBool r yes no .fault .gap) (onBool r' yes' no' .fault .gap) := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · unfold onBool
    split <;> first | assumption | exact .rfl'

theorem onBool_moreRun {r r' : Res V} {yes no yes' no' : Unit → Run} (h : More r r')
    (hy : MoreRun (yes ()) (yes' ())) (hn : MoreRun (no ()) (no' ())) :
    MoreRun (onBool r yes no (.done [] true) .gap) (onBool r' yes' no' (.done [] true) .gap) := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · unfold onBool
    split <;> first | assumption | exact .rfl'

theorem join_more {a a' b b'} (h : MoreRun a a') (k : MoreRun b b') :
    MoreRun (a.join b) (a'.join b') := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · rcases k with ⟨g, rfl⟩ | rfl
    · cases a <;> exact .inl ⟨_, rfl⟩
    · exact .rfl'

theorem runs_more {α} {f f' : α → Run} (h : ∀ a, MoreRun (f a) (f' a)) :
    ∀ {as}, MoreRun (runs f as) (runs f' as)
  | [] => .inr rfl
  | x :: _ => join_more (h x) (runs_more h)

theorem after_more {α} {r r' : Res α} {k k' : α → Run} (h : More r r')
    (hk : ∀ a, MoreRun (k a) (k' a)) : MoreRun (Run.after r k) (Run.after r' k') := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · cases r <;> first | exact hk _ | exact .rfl'

/-- A second link of the same declarations may have more entry points.
It must agree on every body present in the first link. -/
structure Extends (p q : Prog) : Prop where
  defs : p.defs = q.defs
  funcs : ∀ i, nth p.funcs i = none ∨ nth p.funcs i = some .unused ∨ nth p.funcs i = nth q.funcs i
  acts : ∀ i, nth p.acts i = none ∨ nth p.acts i = some .unused ∨ nth p.acts i = nth q.acts i

theorem interp_extends {p q} (ext : Extends p q) : ∀ {n k}, n ≤ k →
    (∀ env e, More ((interp p n).ev env e) ((interp q k).ev env e)) ∧
    ∀ env a, MoreRun ((interp p n).rn env a) ((interp q k).rn env a)
  | 0, _, _ => ⟨fun _ _ => .inl ⟨_, rfl⟩, fun _ _ => .inl ⟨_, rfl⟩⟩
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, k + 1, le => by
    obtain ⟨ev, rn⟩ := interp_extends ext (Nat.le_of_succ_le_succ le)
    constructor
    · intro env e
      simp only [interp]
      cases e with
      | lit => exact .rfl'
      | var => exact .rfl'
      | op => exact (evals_more (ev env)).bind fun _ => .rfl'
      | con => exact (evals_more (ev env)).bind fun _ => .rfl'
      | list => exact (evals_more (ev env)).bind fun _ => .rfl'
      | ite =>
        simp only [evalStep]
        refine onBool_more (ev _ _) ?_ ?_
        · exact ev _ _
        · exact ev _ _
      | let_ => exact (ev _ _).bind fun _ => ev _ _
      | call f args =>
        refine (evals_more (ev env)).bind fun _ => ?_
        rcases ext.funcs f with h | h | h
        · rw [h]; exact .inl ⟨_, rfl⟩
        · rw [h]; cases n <;> exact .inl ⟨_, rfl⟩
        · rw [h]; split <;> first | exact ev _ _ | exact .rfl'
      | all => exact (elements_more (ev _ _)).bind fun _ => quant_more fun _ => ev _ _
      | exists_ => exact (elements_more (ev _ _)).bind fun _ => quant_more fun _ => ev _ _
      | choose => exact (elements_more (ev _ _)).bind fun _ => first_more fun _ => ev _ _
      | collect => exact (elements_more (ev _ _)).bind fun _ =>
          (gather_more fun _ => ev _ _).bind fun _ => .rfl'
      | match_ =>
        refine (ev _ _).bind fun _ => (select_more ev).bind fun r => ?_
        cases r <;> first | exact ev _ _ | exact .rfl'
      | store =>
        simp only [evalStep, evStore, ext.defs]
        exact (ev _ _).bind fun _ => .rfl'
      | enabled a =>
        simp only [evalStep]
        rcases rn env a with ⟨g, e⟩ | e
        · rw [e]; exact .inl ⟨g, rfl⟩
        · rw [← e]; exact .rfl'
      | unused => exact .rfl'
    · intro env a
      simp only [interp]
      cases a with
      | ret => exact after_more (ev _ _) fun _ => .rfl'
      | require =>
        simp only [runStep]
        refine onBool_moreRun (ev _ _) ?_ ?_
        · exact rn _ _
        · exact .rfl'
      | let_ => exact after_more (ev _ _) fun _ => rn _ _
      | ite =>
        simp only [runStep]
        refine onBool_moreRun (ev _ _) ?_ ?_
        · exact rn _ _
        · exact rn _ _
      | any => exact after_more (elements_more (ev _ _)) fun _ => runs_more fun _ => rn _ _
      | arms => exact runs_more fun _ => rn _ _
      | call f args =>
        refine after_more (evals_more (ev env)) fun _ => ?_
        rcases ext.acts f with h | h | h
        · rw [h]; exact .inl ⟨_, rfl⟩
        · rw [h]; cases n <;> exact .inl ⟨_, rfl⟩
        · rw [h]; split <;> first | exact rn _ _ | exact .rfl'
      | bind a b =>
        simp only [runStep]
        rcases rn env a with ⟨g, e⟩ | e
        · rw [e]; exact .inl ⟨g, rfl⟩
        · rw [← e]
          cases (interp p n).rn env a with
          | gap => exact .rfl'
          | done => exact join_more .rfl' (runs_more fun _ => rn _ _)
      | match_ part =>
        refine after_more (ev _ _) fun _ => after_more (select_more ev) fun r => ?_
        cases r <;> first | exact rn _ _ | exact .rfl'
      | unused => exact .rfl'

theorem interp_more {p} : ∀ {n k}, n ≤ k →
    (∀ env e, More ((interp p n).ev env e) ((interp p k).ev env e)) ∧
    ∀ env a, MoreRun ((interp p n).rn env a) ((interp p k).rn env a) :=
  interp_extends (q := p) ⟨rfl, fun _ => .inr (.inr rfl), fun _ => .inr (.inr rfl)⟩

/-- More fuel changes no result except a gap. -/
theorem eval_mono {p n k env e r} (le : n ≤ k) (h : eval p n env e = r)
    (def_ : ∀ g, r ≠ .gap g) : eval p k env e = r := by
  rcases (interp_more (p := p) le).1 env e with ⟨g, m⟩ | m
  · exact absurd (h.symm.trans m) (def_ g)
  · exact m.symm.trans h

theorem run_mono {p n k env a ws f} (le : n ≤ k) (h : run p n env a = .done ws f) :
    run p k env a = .done ws f := by
  rcases (interp_more (p := p) le).2 env a with ⟨g, m⟩ | m
  · cases h.symm.trans m
  · exact m.symm.trans h

end F0.V11.Sym
