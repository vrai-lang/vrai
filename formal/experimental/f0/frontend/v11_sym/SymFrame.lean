import SymTotal

/-!
# Skeletons, assignments and conjuncts that a step left alone

`assign σ ρ` gives each cell of a pattern the value of a term over other cells. `Cube.seats` checks
that such an assignment satisfies the pattern's cube, facts included, and `Cube.fits` that the
pattern then is a given term.

A `Frame` is one predicate decided on one pattern without reading its `any` cells. By `frame_sound`
the predicate has the same value on two states that agree on every other cell. So a conjunct of an
invariant that held before a step still holds after it, if the step changed only `any` cells.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

/-- A cell without a term is `false`, a value that no check relies on. -/
def assign (σ : List Sv) (ρ : Nat → V) : Nat → V := fun i =>
  match nth σ i with
  | some s => s.inst ρ
  | none => .bool false

/-- A linear form over the pattern's cells, as one over the cells of the terms. -/
def Cube.formOf (c : Cube) (σ : List Sv) (k : Int) : List (Int × Nat) → Option Atom
  | [] => some (.const k)
  | (a, i) :: ts => match nth σ i with
    | some s => match s.measure c, c.formOf σ k ts with
      | some x, some y => some ((x.scale a).add y)
      | _, _ => none
    | none => none

theorem formOf_sound {c : Cube} {ρ σ k} (sat : c.Sat ρ) : ∀ {ts x}, c.formOf σ k ts = some x →
    x.eval ρ = k + tsum (assign σ ρ) ts
  | [], _, h => by cases h; simp [const_eval, tsum]
  | (a, i) :: ts, _, h => by
    unfold Cube.formOf at h
    split at h <;> try contradiction
    rename_i s e
    split at h <;> cases h
    rename_i x y hx hy
    have : num (assign σ ρ i) = x.eval ρ := by simp only [assign, e, measure_sound sat hx]
    simp only [add_eval, scale_eval, tsum, this, formOf_sound sat hy]
    omega

def isTrue : Sx Bool → Bool
  | .ok true => true
  | _ => false

theorem isTrue_iff {r} : isTrue r = true ↔ r = .ok true := by
  unfold isTrue; split <;> simp_all

/-- The two terms are equal on every assignment. -/
def Cube.equal (c : Cube) (a b : Sv) : Bool := isTrue (c.same sameDepth a b)

theorem equal_sound {c : Cube} {ρ a b} (sat : c.Sat ρ) (h : c.equal a b = true) :
    a.inst ρ = b.inst ρ := by
  have t := same_tells (n := sameDepth) (a := a) (b := b) sat
  rw [isTrue_iff.mp h] at t
  exact t.mp rfl

def allSome {α β} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a, allSome f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

theorem allSome_map {α β γ} {f : α → Option β} {g : β → γ} {h : α → γ} (one : ∀ a b, f a = some b → g b = h a) :
    ∀ {as bs}, allSome f as = some bs → bs.map g = as.map h
  | [], _, e => by cases e; rfl
  | a :: as, _, e => by
    unfold allSome at e
    split at e <;> cases e
    rename_i k k'
    simp only [List.map_cons, one _ _ k, allSome_map one k']

mutual
/-- Substitute the cells of a picked element, including records and their map entries. -/
def Sv.seated (σ : List Sv) : Sv → Option Sv
  | .val v => some (.val v)
  | .cell i => nth σ i
  | .con t xs => (seatList σ xs).map (.con t)
  | .list xs => (seatList σ xs).map .list
  | _ => none
def seatList (σ : List Sv) : List Sv → Option (List Sv)
  | [] => some []
  | p :: ps => match p.seated σ, seatList σ ps with
    | some s, some ss => some (s :: ss)
    | _, _ => none
end

def Bit.seated (c : Cube) (σ : List Sv) : Bit → Option Bit
  | .lit b => some (.lit b)
  | .cell i => match nth σ i with
    | some s => match s.head c with
      | .cell j => some (.cell j)
      | .val v => some (.lit (isYes v))
      | _ => none
    | none => none
  | .any _ => none

mutual
theorem seated_sound {ρ σ} {p s : Sv} (h : p.seated σ = some s) : s.inst ρ = p.inst (assign σ ρ) := by
  cases p <;> simp only [Sv.seated] at h
  · cases h; rfl
  · simp only [Sv.inst, assign, h]
  · obtain ⟨ys, e, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Sv.inst, Sv.inst, seatList_sound e]
  · obtain ⟨ys, e, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Sv.inst, Sv.inst, seatList_sound e]
  · cases h
  · cases h
private theorem seatList_sound {ρ σ} : ∀ {ps ss}, seatList σ ps = some ss →
    insts ρ ss = insts (assign σ ρ) ps
  | [], _, h => by cases h; rfl
  | p :: ps, _, h => by
    unfold seatList at h
    split at h <;> cases h
    rename_i e es
    rw [insts, insts, seated_sound e, seatList_sound es]
end

theorem bitSeated_sound {c : Cube} {ρ σ} (sat : c.Sat ρ) {g b : Bit} (h : g.seated c σ = some b) :
    b.inst ρ = g.inst (assign σ ρ) := by
  unfold Bit.seated at h
  split at h
  · cases h; rfl
  · split at h <;> try contradiction
    rename_i s e
    have same := head_inst (s := s) sat
    split at h <;> cases h
    all_goals
      rename_i k
      rw [k] at same
      simp only [Bit.inst, assign, e, ← same, Sv.inst]
  · cases h

mutual
/-- The pattern with `σ` for its cells is this term. -/
def Cube.fits (c : Cube) (σ : List Sv) : Sv → Sv → Bool
  | .val v, s => c.equal (.val v) s
  | .cell i, s => match nth σ i with
    | some t => c.equal t s
    | none => false
  | .con t as, s => match s.fields c with
    | some (u, ss) => Nat.beq t u && c.fitAll σ as ss
    | none => false
  | .list xs, s => match s.elems c with
    | some ss => c.fitAll σ xs ss
    | none => false
  | .lin k ts, s => match c.formOf σ k ts with
    | some x => c.equal x.term s
    | none => false
  | .pick gs xs, s => match allSome (Bit.seated c σ) gs, allSome (Sv.seated σ) xs with
    | some hs, some ys => c.equal (.pick hs ys) s
    | _, _ => false
def Cube.fitAll (c : Cube) (σ : List Sv) : List Sv → List Sv → Bool
  | [], [] => true
  | p :: ps, s :: ss => c.fits σ p s && c.fitAll σ ps ss
  | _, _ => false
end

mutual
theorem fits_sound {c : Cube} {ρ σ} (sat : c.Sat ρ) : ∀ {p s : Sv}, c.fits σ p s = true →
    p.inst (assign σ ρ) = s.inst ρ
  | .val v, s, h => equal_sound (a := .val v) sat h
  | .cell i, s, h => by
    unfold Cube.fits at h
    split at h
    · rename_i t e
      simp only [Sv.inst, assign, e]
      exact equal_sound sat h
    · cases h
  | .con t as, s, h => by
    unfold Cube.fits at h
    split at h
    · rename_i e
      simp only [Bool.and_eq_true] at h
      rw [fields_sound sat e, Sv.inst, Nat.eq_of_beq_eq_true h.1, fitAll_sound sat h.2]
    · cases h
  | .list xs, s, h => by
    unfold Cube.fits at h
    split at h
    · rename_i e
      rw [elems_sound sat e, Sv.inst, fitAll_sound sat h]
    · cases h
  | .lin k ts, s, h => by
    unfold Cube.fits at h
    split at h
    · rename_i x e
      rw [← equal_sound sat h, term_inst, formOf_sound sat e, Sv.inst]
    · cases h
  | .pick gs xs, s, h => by
    unfold Cube.fits at h
    split at h
    · rename_i hs ys e e'
      rw [← equal_sound sat h, Sv.inst, Sv.inst, insts_map, insts_map,
        allSome_map (fun _ _ => bitSeated_sound sat) e, allSome_map (fun _ _ => seated_sound) e']
    · cases h
theorem fitAll_sound {c : Cube} {ρ σ} (sat : c.Sat ρ) : ∀ {ps ss : List Sv},
    c.fitAll σ ps ss = true → insts (assign σ ρ) ps = insts ρ ss
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, s :: ss, h => by
    simp only [Cube.fitAll, Bool.and_eq_true] at h
    simp only [insts, fits_sound sat h.1, fitAll_sound sat h.2]
end

/-- Whether a term is one of `vs`, as a term. -/
def Cube.marks (c : Cube) (t : Sv) (vs : List V) : Option Sv :=
  match t.head c with
  | .cell i => c.member i vs
  | t => match t.known c with
    | some v => some (.val (.bool (mem v vs)))
    | none => none

theorem marks_sound {c : Cube} {ρ t vs s} (sat : c.Sat ρ) (h : c.marks t vs = some s) :
    s.inst ρ = .bool (mem (t.inst ρ) vs) := by
  rw [← head_inst (s := t) sat]
  unfold Cube.marks at h
  split at h
  · rename_i e; rw [e]; exact member_sound sat h
  · split at h <;> cases h
    rename_i e
    rw [known_sound sat e]; rfl

/-- Only unary constructors with the same tag contribute possible payloads. -/
def payloadOf (tag : Nat) : V → Option V
  | .con t [v] => if Nat.beq tag t then some v else none
  | _ => none

/-- The two bounds that suffice for membership in a listed integer interval.
Peel unary constructors on both sides. Check the whole list after projection:
matching endpoints alone would accept a missing payload. -/
def Cube.slotBounds (c : Cube) (s : Sv) (vs : List V) : Option (Atom × Atom) :=
  match s with
  | .con t [x] => c.slotBounds x (vs.filterMap (payloadOf t))
  | _ => match s.form c, vs with
    | some a, .int lo :: rest =>
      if (V.list vs).same (.list ((intsFrom lo (rest.length + 1)).map V.int)) then
        some ((Atom.const lo).sub a, a.sub (.const (lo + rest.length)))
      else none
    | _, _ => none

theorem slotBounds_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {s vs low high},
    c.slotBounds s vs = some (low, high) → c.entails low = true → c.entails high = true → s.inst ρ ∈ vs
  | s, vs, low, high, h, l, u => by
    unfold Cube.slotBounds at h
    split at h
    · rename_i t x
      have m := slotBounds_sound (s := x) sat h l u
      obtain ⟨v, hv, e⟩ := List.mem_filterMap.mp m
      unfold payloadOf at e
      split at e <;> try contradiction
      rename_i tag w
      split at e <;> try contradiction
      rename_i same
      cases Nat.eq_of_beq_eq_true same
      cases e
      exact hv
    · split at h <;> try contradiction
      rename_i a lo rest ha
      split at h <;> try contradiction
      rename_i span
      cases h
      have hl := entails_sound sat l
      have hu := entails_sound sat u
      simp only [Atom.Holds, sub_eval, const_eval] at hl hu
      have eq := V.list.inj (same_iff.mp span)
      rw [eq, ← range_ints, form_sound sat ha]
      refine List.mem_map.mpr ⟨(a.eval ρ - lo).toNat, List.mem_range.mpr (by omega), ?_⟩
      simp only [V.int.injEq, Int.ofNat_eq_natCast]
      omega

/-- Every value that the term can have is in the domain. A mark must say what the term for its cell says. -/
def Cube.inDom (c : Cube) (σ : List Sv) (d : Dom) (s : Sv) : Bool :=
  match d with
  | .any => true
  | .int => (s.form c).isSome
  | .fin vs => match s.range c with
    | some ws => ws.all fun w => mem w vs
    | none => match c.slotBounds s vs with
      | some (low, high) => c.entails low && c.entails high
      | none => false
  | .mark i vs => match nth σ i with
    | some t => match c.marks t vs with
      | some r => c.equal s r
      | none => false
    | none => false

theorem inDom_sound {c : Cube} {ρ σ d s} (sat : c.Sat ρ) (h : c.inDom σ d s = true) :
    d.Has (assign σ ρ) (s.inst ρ) := by
  unfold Cube.inDom at h
  split at h
  · trivial
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, form_sound sat e⟩
  · split at h
    · rename_i ws e
      exact mem_iff.mp (List.all_eq_true.mp h _ (range_sound sat e))
    · split at h <;> try contradiction
      rename_i low high e
      simp only [Bool.and_eq_true] at h
      exact slotBounds_sound sat e h.1 h.2
  · split at h <;> try contradiction
    rename_i t e
    split at h <;> try contradiction
    rename_i r k
    simp only [Dom.Has, assign, e]
    rw [equal_sound sat h, marks_sound sat k]

/-- The terms satisfy the pattern's cube: one for each cell, in its domain, and every fact holds. -/
def Cube.seats (c : Cube) (σ : List Sv) (pat : Cube) : Bool :=
  zipAll (c.inDom σ) pat.doms σ && pat.facts.all fun a => match c.formOf σ a.k a.ts with
    | some x => c.entails x
    | none => false

theorem zipAll_nth {α β} {f : α → β → Bool} : ∀ {as bs}, zipAll f as bs = true → ∀ {i a},
    nth as i = some a → ∃ b, nth bs i = some b ∧ f a b = true
  | [], _, _, _, _, e => by cases e
  | _ :: _, [], h, _, _, _ => by cases h
  | x :: as, y :: bs, h, i, a, e => by
    simp only [zipAll, Bool.and_eq_true] at h
    cases i with
    | zero => cases e; exact ⟨y, rfl, h.1⟩
    | succ i => exact zipAll_nth h.2 e

theorem seats_sound {c pat : Cube} {ρ σ} (sat : c.Sat ρ) (h : c.seats σ pat = true) :
    pat.Sat (assign σ ρ) := by
  simp only [Cube.seats, Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro i d e
    obtain ⟨s, k, m⟩ := zipAll_nth h.1 e
    rw [show assign σ ρ i = s.inst ρ by simp only [assign, k]]
    exact inDom_sound sat m
  · intro a m
    have := h.2 a m
    split at this
    · rename_i x e
      have := entails_sound sat this
      simp only [Atom.Holds, Atom.eval] at *
      rw [← formOf_sound sat e]; exact this
    · cases this

/-! ## Frames -/

/-- Predicate `f` of a table, decided on a pattern. The leaves claim nothing: the check is that the
evaluator decides there. -/
structure Frame where
  table : Table
  f : Nat
  doms : List Dom
  pat : Sv
  tree : Case Unit
  /-- What the tree may take for granted. Both states have to satisfy it. -/
  facts : List Atom := []
  /-- The frame is about the states of the hint, cell by cell, so that `Land.rest` may use it. `Frame.placed` checks it. -/
  whole : Bool := false

def Frame.cube (r : Frame) : Cube := ⟨r.doms, r.facts⟩

/-- The evaluator gives a known value or a fault. -/
def known (c : Cube) (r : Sr) : Bool :=
  match r with
  | .ok s => (s.known c).isSome
  | .fault => true
  | .need _ => false

/-- The tree decides the predicate. No hypothesis is in scope. -/
def Frame.decides (T : Tables) (r : Frame) : Bool :=
  Case.check T (fun x _ => known x.cube (sev (T r.table) x.cube budget [r.pat] (.call r.f [.var 0])))
    deep ⟨r.cube, []⟩ r.tree

/-- Two assignments that differ only on `any` cells. -/
def Agree (c : Cube) (ρ ρ' : Nat → V) : Prop := ∀ i, nth c.doms i ≠ some .any → ρ i = ρ' i

theorem agree_tsum {c : Cube} {ρ ρ'} (agree : Agree c ρ ρ') : ∀ {ts}, c.terms ts = true →
    tsum ρ ts = tsum ρ' ts
  | [], _ => rfl
  | (a, i) :: ts, h => by
    simp only [Cube.terms, Bool.and_eq_true] at h
    have : nth c.doms i ≠ some .any := fun e => by
      have := h.1
      unfold Cube.read at this
      rw [e] at this
      cases this
    simp only [tsum, agree i this, agree_tsum agree h.2]

/-- A case leaves `any` cells as they are. -/
theorem casesOf_any {c : Cube} {i j ds v d} (h : c.casesOf i = some ds) (m : (v, d) ∈ ds)
    (a : nth c.doms j = some .any) : nth d.doms j = some .any := by
  have keep : ∀ k vs us, nth c.doms k = some (.fin us) → nth (c.narrow k vs).doms j = some .any := by
    intro k vs us e
    have ne : k ≠ j := fun kj => by rw [← kj, e] at a; cases a
    simp only [Cube.narrow, nth_get, List.getElem?_set, ne, ite_false]
    rw [← nth_get, a]
  unfold Cube.casesOf at h
  split at h
  · rename_i vs e
    cases h
    obtain ⟨w, _, q⟩ := List.mem_map.mp m
    injection q with _ q
    exact q ▸ keep i _ _ e
  · split at h <;> cases h
    rename_i us k
    rcases List.mem_cons.mp m with m | m
    · injection m with _ q; exact q ▸ keep _ _ _ k
    · injection List.mem_singleton.mp m with _ q; exact q ▸ keep _ _ _ k
  · cases h

/-- Both assignments go to the same case. -/
theorem open_same {T ρ ρ'} {c : Cube} {m : Move} {xs} (h : m.open T ⟨c, []⟩ = some xs)
    (sat : c.Sat ρ) (sat' : c.Sat ρ') (agree : Agree c ρ ρ') :
    ∃ d : Cube, ⟨d, []⟩ ∈ xs ∧ d.Sat ρ ∧ d.Sat ρ' ∧ Agree d ρ ρ' := by
  cases m with
  | split i =>
    simp only [Move.open] at h
    split at h <;> cases h
    rename_i ds e
    have same : ρ i = ρ' i := agree i fun d => by simp [Cube.casesOf, d] at e
    obtain ⟨d, m⟩ := casesOf_has sat e
    refine ⟨d, List.mem_map_of_mem (f := fun d : V × Cube => (⟨d.2, []⟩ : Ctx)) m, casesOf_sat sat e m,
      casesOf_sat sat' e (same ▸ m), fun j k => agree j fun a => k ?_⟩
    exact casesOf_any e m a
  | ask a =>
    simp only [Move.open] at h
    split at h <;> cases h
    rename_i w
    have same : a.eval ρ = a.eval ρ' := by simp only [Atom.eval, agree_tsum agree w]
    by_cases k : a.Holds ρ
    · exact ⟨_, List.mem_cons_self, sat_know sat k, sat_know sat' (by unfold Atom.Holds; rw [← same]; exact k), agree⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, sat_know sat (neg_holds.mpr k),
        sat_know sat' (neg_holds.mpr (by unfold Atom.Holds; rw [← same]; exact k)), agree⟩
  | pin i lo n =>
    simp only [Move.open] at h
    split at h <;> try contradiction
    rename_i d
    split at h <;> cases h
    rename_i b
    simp only [Bool.and_eq_true] at b
    have same : ρ i = ρ' i := agree i (by rw [d]; simp)
    obtain ⟨k, m, e⟩ := pin_value sat d b.1 b.2
    refine ⟨c.fix i (ρ i), ?_, sat_fix sat, same ▸ sat_fix sat', fun j k => ?_⟩
    · rw [e]
      exact List.mem_map_of_mem (f := fun k => (⟨c.fix i (.int (lo + Int.ofNat k)), []⟩ : Ctx)) m
    · by_cases ij : i = j
      · exact ij ▸ same
      · refine agree j fun e => k ?_
        simp only [Cube.fix, Cube.narrow, nth_get, List.getElem?_set, ij, ite_false]
        rw [← nth_get, e]
  | vacuous i => cases h
  | «absurd» ws =>
    simp only [Move.open] at h
    split at h <;> cases h
    rename_i r
    exact absurd sat (farkas r)
  | part i j => cases h

theorem known_same {c : Cube} {ρ ρ' p n env e} (sat : c.Sat ρ) (sat' : c.Sat ρ')
    (h : known c (sev p c n env e) = true) :
    eval p n (env.map (Sv.inst ρ)) e = eval p n (env.map (Sv.inst ρ')) e := by
  cases r : sev p c n env e with
  | ok s =>
    rw [r] at h
    obtain ⟨v, k⟩ := Option.isSome_iff_exists.mp h
    rw [sev_ok sat r, sev_ok sat' r, known_sound sat k, known_sound sat' k]
  | fault => rw [sev_fault sat r, sev_fault sat' r]
  | need => rw [r] at h; cases h

theorem decides_same {T : Tables} {p n env e ρ ρ'} : ∀ {k c} {t : Case Unit},
    Case.check T (fun x _ => known x.cube (sev p x.cube n env e)) k ⟨c, []⟩ t = true →
    c.Sat ρ → c.Sat ρ' → Agree c ρ ρ' →
    eval p n (env.map (Sv.inst ρ)) e = eval p n (env.map (Sv.inst ρ')) e
  | 0, _, _, h, _, _, _ => by cases h
  | _ + 1, _, .leaf _, h, sat, sat', _ => known_same sat sat' h
  | k + 1, c, .move m kids, h, sat, sat', agree => by
    simp only [Case.check] at h
    split at h
    · rename_i xs e
      obtain ⟨d, m, s, s', a⟩ := open_same e sat sat' agree
      obtain ⟨t, h⟩ := zipAll_mem h _ m
      exact decides_same h s s' a
    · cases h

/-- The predicate reads no `any` cell, so it cannot tell the two states apart. -/
theorem frame_sound {T : Tables} {r : Frame} {ρ ρ'} (h : r.decides T = true) (sat : r.cube.Sat ρ)
    (sat' : r.cube.Sat ρ') (agree : Agree r.cube ρ ρ') :
    eval (T r.table) budget [r.pat.inst ρ] (.call r.f [.var 0]) =
      eval (T r.table) budget [r.pat.inst ρ'] (.call r.f [.var 0]) :=
  decides_same (env := [r.pat]) h sat sat' agree

/-! ## Predicates of a state -/

theorem call_body {p n f w} : eval p (n + 2) [] (.call f [.lit w]) = match nth p.funcs f with
    | some b => eval p (n + 1) [w] b
    | none => bad "function" := rfl

/-- Predicate `f` of a table gives `b` on `w`, asked as the loader and `Program.slots` ask. -/
def Tests (T : Tables) (tb : Table) (f : Nat) (b : Bool) (w : V) : Prop :=
  eval (T tb) budget [] (.call f [.lit w]) = .ok (.bool b)

theorem call_lit {p n f w} : eval p (n + 2) [] (.call f [.lit w]) = eval p (n + 2) [w] (.call f [.var 0]) :=
  rfl

theorem tests_iff {T tb f b w} :
    Tests T tb f b w ↔ eval (T tb) budget [w] (.call f [.var 0]) = .ok (.bool b) := by
  unfold Tests
  rw [show budget = budget - 2 + 2 from rfl, call_lit]

/-- What a predicate of a state looks like as a hypothesis. -/
def testHyp (tb : Table) (f : Nat) (b : Bool) (s : Sv) : Hyp := ⟨tb, budget, [s], .call f [.var 0], b⟩

theorem testHyp_iff {T ρ tb f b s} : (testHyp tb f b s).Holds T ρ ↔ Tests T tb f b (s.inst ρ) :=
  tests_iff.symm

/-- Why a predicate has a value on a term. -/
inductive Why where
  /-- Evaluate it, case by case. -/
  | case (t : Case Unit)
  /-- Prove it part by part. A tree for the whole predicate would multiply the cases of its conjuncts. -/
  | parts (t : Total)
  /-- A hypothesis says so of an equal argument, with no more fuel than is asked for. -/
  | hyp (i : Nat)
  /-- A hypothesis says so of a state from which this one differs only at the frame's `any` cells.
  Each pair has what the frame's cell is before and after. -/
  | same (i : Nat) (frame : Nat) (cells : List (Sv × Sv))

/-- The hypothesis is the same function of the same table, applied to an equal value. -/
def Hyp.says (T : Tables) (c : Cube) (h : Hyp) (tb : Table) (f : Nat) (b : Bool) (s : Sv) : Bool :=
  tb.same h.table && (beqBool h.value b && match h.fuel, h.body with
    | n + 1, .call g args => Nat.beq f g && (Nat.ble (n + 1) budget &&
        match sEvals (sev (T h.table) c n h.env) args with
        | .ok [a] => c.equal a s
        | _ => false)
    | _, _ => false)

theorem says_sound {T c ρ} {h : Hyp} {tb f b s} (sat : c.Sat ρ) (e : h.says T c tb f b s = true)
    (holds : h.Holds T ρ) : Tests T tb f b (s.inst ρ) := by
  obtain ⟨tb', fuel, env, body, value⟩ := h
  simp only [Hyp.says, Bool.and_eq_true] at e
  obtain ⟨t, v, e⟩ := e
  cases table_same t
  cases beqBool_iff.mp v
  split at e
  · rename_i n g args
    simp only [Bool.and_eq_true] at e
    obtain ⟨fg, le, e⟩ := e
    cases Nat.eq_of_beq_eq_true fg
    split at e
    · rename_i a vals
      have a' := evals_agrees (es := args)
        fun e => sev_agrees (p := T tb) (n := n) (env := env) (e := e) sat
      rw [vals] at a'
      change (evals (eval (T tb) n _) args).bind _ = _ at holds
      rw [show evals _ _ = _ from a'] at holds
      simp only [insts, equal_sound sat e] at holds
      unfold Tests
      rw [show budget = budget - 2 + 2 from rfl, call_body]
      simp only [Res.bind] at holds
      split at holds
      · rename_i b' e
        rw [e]
        exact eval_mono (p := T tb) (Nat.le_of_succ_le_succ (Nat.ble_eq.mp le)) holds (by nofun)
      · cases holds
    · cases e
  · cases e

/-- A cell of the frame after the step: free if it is `any`, else what it was. -/
def after : List Dom → List (Sv × Sv) → List Sv
  | .any :: ds, (_, b) :: cs => b :: after ds cs
  | _ :: ds, (a, _) :: cs => a :: after ds cs
  | _, _ => []

theorem after_agree {ρ} : ∀ {ds cs}, Agree ⟨ds, []⟩ (assign (cs.map (·.1)) ρ) (assign (after ds cs) ρ) ∨
    cs.length ≠ ds.length
  | [], [] => .inl fun _ _ => rfl
  | [], _ :: _ => .inr (by simp)
  | _ :: _, [] => .inr (by simp)
  | d :: ds, (a, b) :: cs => by
    rcases after_agree (ds := ds) (cs := cs) (ρ := ρ) with h | h
    · refine .inl fun i k => ?_
      cases i with
      | zero => cases d <;> first | rfl | exact absurd rfl k
      | succ i =>
        have := h i k
        cases d <;> exact this
    · exact .inr (by simpa using h)

def Why.check (T : Tables) (frames : List Frame) (x : Ctx) (tb : Table) (f : Nat) (b : Bool) (s : Sv) :
    Why → Bool
  | .case t => Case.check T (fun x _ => match
      (sev (T tb) x.cube budget [s] (.call f [.var 0])).bind (Sv.truth x.cube) with
      | .ok r => beqBool r b
      | _ => false) deep x t
  | .parts t => t.check T tb deep (some b) x budget [s] (.call f [.var 0])
  | .hyp i => match nth x.hyps i with
    | some h => h.says T x.cube tb f b s
    | none => false
  | .same i j cells => match nth x.hyps i, nth frames j with
    | some ⟨tb', n, [old], .call g [.var 0], b'⟩, some r =>
      tb.same tb' && (tb.same r.table && (Nat.beq f g && (Nat.beq f r.f && (Nat.beq n budget &&
        (beqBool b' b && (Nat.beq cells.length r.doms.length &&
          (x.cube.seats (cells.map (·.1)) r.cube && (x.cube.seats (after r.doms cells) r.cube &&
            (x.cube.fits (cells.map (·.1)) r.pat old && x.cube.fits (after r.doms cells) r.pat s)))))))))
    | _, _ => false

theorem why_sound {T : Tables} {frames : List Frame} {x tb f b s ρ} {w : Why}
    (all : ∀ r ∈ frames, r.decides T = true) (v : x.Valid T ρ)
    (h : w.check T frames x tb f b s = true) : Tests T tb f b (s.inst ρ) := by
  cases w with
  | case t =>
    refine case_sound (P := Tests T tb f b (s.inst ρ)) (fun y _ v h => ?_) v h
    have one := truth_cases v.sat
      (sev_agrees (p := T tb) (n := budget) (env := [s]) (e := .call f [.var 0]) v.sat)
    split at h
    · rename_i e
      rw [e] at one
      rw [tests_iff, ← beqBool_iff.mp h]
      exact one
    · cases h
  | parts t =>
    obtain ⟨r, e, w⟩ := total_sound (t := t) h ρ v
    cases beqBool_iff.mp w
    exact tests_iff.mpr e
  | hyp i =>
    simp only [Why.check] at h
    split at h
    · rename_i e; exact says_sound v.sat h (v.hyps _ (nth_mem e))
    · cases h
  | same i j cells =>
    simp only [Why.check] at h
    split at h
    · rename_i tb' n old g b' r e k
      simp only [Bool.and_eq_true] at h
      obtain ⟨t1, t2, f1, f2, n1, b1, len, s1, s2, p1, p2⟩ := h
      cases table_same t1
      cases Nat.eq_of_beq_eq_true f1
      cases Nat.eq_of_beq_eq_true n1
      cases beqBool_iff.mp b1
      have before : Tests T tb f b (old.inst ρ) := tests_iff.mpr (v.hyps _ (nth_mem e))
      have agree := (after_agree (ds := r.doms) (cs := cells) (ρ := ρ)).resolve_right
        (fun ne => ne (Nat.eq_of_beq_eq_true len))
      have same := frame_sound (all r (nth_mem k)) (seats_sound v.sat s1) (seats_sound v.sat s2) agree
      rw [fits_sound v.sat p1, fits_sound v.sat p2, ← table_same t2, ← Nat.eq_of_beq_eq_true f2] at same
      rw [tests_iff, ← same]
      exact tests_iff.mp before
    · cases h

end F0.V11.Sym
