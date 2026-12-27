import SymValue

/-!
# Linear forms and checked arithmetic

Every bound that the evaluator uses comes from `Cube.entails`: interval bounds from the domains and
from facts about one cell, or a stored fact with the same terms. `Cube.decide` proves a form at most
0, proves it at least 1, or asks. `fitS` is the overflow check of `V11Core.fit` at the same place and
width, so `(INT_MAX + 1) - 1` still faults.

`farkas` refutes facts that have no solution. The weights are natural numbers, so none is negative.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

theorem ile_iff {a b : Int} : ile a b = true ↔ a ≤ b := by
  unfold ile
  have s := icmp_swap a b
  cases h : icmp a b
  · have := icmp_lt.mp h; simp; omega
  · have := icmp_eq.mp h; simp; omega
  · rw [h] at s
    have := icmp_lt.mp s.symm
    simp; omega

theorem ilt_iff {a b : Int} : ilt a b = true ↔ a < b := by
  unfold ilt
  cases h : icmp a b
  · simp [icmp_lt.mp h]
  · have := icmp_eq.mp h; simp; omega
  · have : ¬ a < b := fun k => by rw [icmp_lt.mpr k] at h; cases h
    simp; omega

theorem isZero_iff {a : Int} : isZero a = true ↔ a = 0 := by
  unfold isZero
  cases h : icmp a 0
  · have := icmp_lt.mp h; simp; omega
  · simp [icmp_eq.mp h]
  · have : a ≠ 0 := fun k => by rw [icmp_eq.mpr k] at h; cases h
    simp [this]

/-! ## Forms -/

/-- Add `a · cell i` to terms in ascending order of cells. A term that vanishes is dropped. -/
def addTerm (a : Int) (i : Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => if isZero a then [] else [(a, i)]
  | (b, j) :: ts => match ncmp i j with
    | .lt => if isZero a then (b, j) :: ts else (a, i) :: (b, j) :: ts
    | .eq => if isZero (a + b) then ts else (a + b, j) :: ts
    | .gt => (b, j) :: addTerm a i ts

theorem addTerm_sum {ρ a i} : ∀ {ts}, tsum ρ (addTerm a i ts) = a * num (ρ i) + tsum ρ ts
  | [] => by
    unfold addTerm
    split
    · rename_i h; simp [isZero_iff.mp h, tsum]
    · rfl
  | (b, j) :: ts => by
    unfold addTerm
    split
    · split
      · rename_i h; simp [isZero_iff.mp h]
      · rfl
    · rename_i e
      cases ncmp_eq.mp e
      split
      · rename_i h
        have h := isZero_iff.mp h
        have : a * num (ρ i) + b * num (ρ i) = 0 := by rw [← Int.add_mul, h, Int.zero_mul]
        simp only [tsum]; omega
      · simp only [tsum, Int.add_mul]; omega
    · simp only [tsum, addTerm_sum (ts := ts)]; omega

def addTerms : List (Int × Nat) → List (Int × Nat) → List (Int × Nat)
  | [], us => us
  | (a, i) :: ts, us => addTerm a i (addTerms ts us)

theorem addTerms_sum {ρ us} : ∀ {ts}, tsum ρ (addTerms ts us) = tsum ρ ts + tsum ρ us
  | [] => by simp [addTerms, tsum]
  | (a, i) :: ts => by simp only [addTerms, addTerm_sum, addTerms_sum (ts := ts), tsum]; omega

def scaleTerms (m : Int) : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | (a, i) :: ts => (m * a, i) :: scaleTerms m ts

theorem scaleTerms_sum {ρ m} : ∀ {ts}, tsum ρ (scaleTerms m ts) = m * tsum ρ ts
  | [] => by simp [scaleTerms, tsum]
  | (a, i) :: ts => by
    simp only [scaleTerms, tsum, scaleTerms_sum (ts := ts), Int.mul_add, Int.mul_assoc]

def Atom.const (k : Int) : Atom := ⟨k, []⟩
def Atom.add (a b : Atom) : Atom := ⟨a.k + b.k, addTerms a.ts b.ts⟩
def Atom.scale (m : Int) (a : Atom) : Atom :=
  if isZero m then .const 0 else ⟨m * a.k, scaleTerms m a.ts⟩
def Atom.sub (a b : Atom) : Atom := a.add (b.scale (-1))
/-- Over the integers, `t ≤ 0` fails exactly when `1 - t ≤ 0`. -/
def Atom.neg (a : Atom) : Atom := (Atom.const 1).sub a

theorem const_eval {ρ k} : (Atom.const k).eval ρ = k := by simp [Atom.const, Atom.eval, tsum]
theorem add_eval {ρ a b} : (Atom.add a b).eval ρ = a.eval ρ + b.eval ρ := by
  simp only [Atom.add, Atom.eval, addTerms_sum]; omega
theorem scale_eval {ρ m a} : (Atom.scale m a).eval ρ = m * a.eval ρ := by
  unfold Atom.scale
  split
  · rename_i h; simp [isZero_iff.mp h, const_eval]
  · simp only [Atom.eval, scaleTerms_sum, Int.mul_add]
theorem sub_eval {ρ a b} : (Atom.sub a b).eval ρ = a.eval ρ - b.eval ρ := by
  simp only [Atom.sub, add_eval, scale_eval]; omega
theorem neg_holds {ρ a} : (Atom.neg a).Holds ρ ↔ ¬ a.Holds ρ := by
  simp only [Atom.neg, Atom.Holds, sub_eval, const_eval]; omega

/-! ## Bounds -/

def imax (a b : Int) : Int := if ile a b then b else a
def imin (a b : Int) : Int := if ile a b then a else b

theorem imax_le {a b} : a ≤ imax a b ∧ b ≤ imax a b := by
  unfold imax
  split
  · rename_i h; exact ⟨ile_iff.mp h, Int.le_refl _⟩
  · rename_i h
    have : ¬ a ≤ b := fun k => h (ile_iff.mpr k)
    omega

/-- The smaller of two upper bounds that may be missing. -/
def tighter : Option Int → Option Int → Option Int
  | some a, some b => some (imin a b)
  | some a, none => some a
  | none, b => b

theorem tighter_sound {x : Int} {p q} (hp : ∀ h, p = some h → x ≤ h) (hq : ∀ h, q = some h → x ≤ h) :
    ∀ h, tighter p q = some h → x ≤ h := by
  intro h e
  cases p <;> cases q <;> simp only [tighter, Option.some.injEq, reduceCtorEq] at e
  · exact hq h (by rw [e])
  · exact hp h (by rw [e])
  · subst e; unfold imin; split
    · exact hp _ rfl
    · exact hq _ rfl

/-- The greatest value of `f` on a list. -/
def overBy (f : V → Int) : List V → Option Int
  | [] => none
  | v :: vs => match overBy f vs with
    | some h => some (imax (f v) h)
    | none => match vs with
      | [] => some (f v)
      | _ => none

theorem overBy_sound {f v} : ∀ {vs h}, overBy f vs = some h → v ∈ vs → f v ≤ h
  | [], _, h, _ => by cases h
  | w :: vs, h, e, m => by
    unfold overBy at e
    split at e
    · rename_i h' e'
      cases e
      rcases List.mem_cons.mp m with rfl | m
      · exact imax_le.1
      · exact Int.le_trans (overBy_sound e' m) imax_le.2
    · split at e <;> cases e
      cases List.mem_singleton.mp m
      exact Int.le_refl _

/-- Compiled writers scan a finite domain with one running maximum. Seed
from the first value, since every score may be negative. -/
@[inline] def overByScan (f : V → Int) : List V → Option Int
  | [] => none
  | v :: vs => some (vs.foldl (fun m w => max m (f w)) (f v))

@[csimp] theorem overBy_scan : @overBy = @overByScan := by
  funext f vs
  have step (a b : Int) (xs : List V) :
      xs.foldl (fun m w => max m (f w)) (max a b) =
        max a (xs.foldl (fun m w => max m (f w)) b) := by
    induction xs generalizing b with
    | nil => rfl
    | cons w ws ih => rw [List.foldl_cons, Int.max_assoc, ih, List.foldl_cons]
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    unfold overBy
    rw [ih]
    cases vs with
    | nil => rfl
    | cons w ws =>
      simp only [overByScan, List.foldl_cons, step]
      simp only [imax, ile_iff, Int.max_def]

/-- The greatest `a · z` over a domain. -/
def overDomain (a : Int) (vs : List V) : Option Int := overBy (fun v => a * num v) vs

/-- Multiplication preserves order for nonnegative coefficients and
reverses it otherwise. Scale the extremum only once per finite domain. -/
private def scaleExtremum (a : Int) : List V → Option Int
  | [] => none
  | v :: vs => some (a * (if 0 ≤ a then
      vs.foldl (fun z w => max z (num w)) (num v)
    else
      vs.foldl (fun z w => min z (num w)) (num v)))

@[csimp] theorem overDomain_scale : @overDomain = @scaleExtremum := by
  funext a vs
  rw [overDomain, overBy_scan]
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [overByScan, scaleExtremum, Option.some.injEq]
    split
    · rename_i pos
      have step (x y : Int) : max (a * x) (a * y) = a * max x y := by
        rcases Int.le_total x y with h | h
        · rw [Int.max_eq_right h, Int.max_eq_right (Int.mul_le_mul_of_nonneg_left h pos)]
        · rw [Int.max_eq_left h, Int.max_eq_left (Int.mul_le_mul_of_nonneg_left h pos)]
      generalize num v = z
      induction vs generalizing z with
      | nil => rfl
      | cons w ws ih => rw [List.foldl_cons, List.foldl_cons, step, ih]
    · rename_i neg
      have nonpos : a ≤ 0 := by omega
      have step (x y : Int) : max (a * x) (a * y) = a * min x y := by
        rcases Int.le_total x y with h | h
        · rw [Int.min_eq_left h, Int.max_eq_left (Int.mul_le_mul_of_nonpos_left nonpos h)]
        · rw [Int.min_eq_right h, Int.max_eq_right (Int.mul_le_mul_of_nonpos_left nonpos h)]
      generalize num v = z
      induction vs generalizing z with
      | nil => rfl
      | cons w ws ih => rw [List.foldl_cons, List.foldl_cons, step, ih]

theorem overDomain_sound {a v vs h} (e : overDomain a vs = some h) (m : v ∈ vs) : a * num v ≤ h :=
  overBy_sound (f := fun v => a * num v) e m

/-- An upper bound of `a · cell i` from the facts `k + cell i ≤ 0` and `k - cell i ≤ 0`. -/
def overFacts (a : Int) (i : Nat) : List Atom → Option Int
  | [] => none
  | ⟨k, [(b, j)]⟩ :: rest =>
    if Nat.beq i j && (isZero (b - 1) && ile 0 a || isZero (b + 1) && ile a 0) then
      tighter (some (-(b * a * k))) (overFacts a i rest)
    else overFacts a i rest
  | _ :: rest => overFacts a i rest

theorem overFacts_sound {ρ a i} : ∀ {fs}, (∀ f ∈ fs, Atom.Holds ρ f) →
    ∀ h, overFacts a i fs = some h → a * num (ρ i) ≤ h
  | [], _, _, h => by cases h
  | f :: fs, all, h, e => by
    have rest := overFacts_sound (a := a) (i := i) (fs := fs)
      fun g m => all g (List.mem_cons_of_mem _ m)
    unfold overFacts at e
    split at e
    · contradiction
    · rename_i k b j _ x
      cases x
      split at e
      · rename_i c
        refine tighter_sound (fun h e => ?_) rest h e
        cases e
        have fact := all _ List.mem_cons_self
        simp only [Atom.Holds, Atom.eval, tsum] at fact
        simp only [Bool.and_eq_true, Bool.or_eq_true, isZero_iff, ile_iff] at c
        obtain ⟨ij, c⟩ := c
        cases Nat.eq_of_beq_eq_true ij
        rcases c with ⟨b1, a0⟩ | ⟨b1, a0⟩
        · have : b = 1 := by omega
          subst this
          have := Int.mul_le_mul_of_nonneg_left (show num (ρ i) ≤ -k by omega) a0
          rw [Int.mul_neg] at this
          simpa using this
        · have : b = -1 := by omega
          subst this
          have := Int.mul_le_mul_of_nonneg_left (show -num (ρ i) ≤ -k by omega)
            (show 0 ≤ -a by omega)
          rw [Int.neg_mul_neg, Int.neg_mul_neg] at this
          have e : -(-1 * a * k) = a * k := by simp [Int.neg_mul]
          rw [e]; exact this
      · exact rest h e
    · rename_i x
      cases x
      exact rest h e

def Cube.overTerm (c : Cube) (a : Int) (i : Nat) : Option Int :=
  match nth c.doms i with
  | some (.fin vs) => tighter (overDomain a vs) (overFacts a i c.facts)
  | _ => overFacts a i c.facts

theorem overTerm_sound {c : Cube} {ρ a i} (sat : c.Sat ρ) : ∀ h, c.overTerm a i = some h →
    a * num (ρ i) ≤ h := by
  intro h e
  unfold Cube.overTerm at e
  split at e
  · rename_i vs d
    exact tighter_sound (fun h e => overDomain_sound e (sat.1 i _ d)) (overFacts_sound sat.2) h e
  · exact overFacts_sound sat.2 h e

/-- The marks of cell `i` in a form, and the rest of the form. -/
def Cube.marksOf (c : Cube) (i : Nat) : List (Int × Nat) → List (Int × List V) × List (Int × Nat)
  | [] => ([], [])
  | (a, n) :: ts => match c.marksOf i ts with
    | (ms, rest) => match nth c.doms n with
      | some (.mark j vs) => if Nat.beq i j then ((a, vs) :: ms, rest) else (ms, (a, n) :: rest)
      | _ => (ms, (a, n) :: rest)

/-- What these marks count for if the cell holds `v`. -/
def marksAt (v : V) : List (Int × List V) → Int
  | [] => 0
  | (a, vs) :: ms => if mem v vs then a + marksAt v ms else marksAt v ms

theorem marksAt_cons {v a vs ms} : marksAt v ((a, vs) :: ms) = a * num (.bool (mem v vs)) + marksAt v ms := by
  simp only [marksAt]
  cases mem v vs <;> simp [num]

theorem marksOf_sound {c : Cube} {ρ i} (sat : c.Sat ρ) : ∀ {ts ms rest}, c.marksOf i ts = (ms, rest) →
    tsum ρ ts = marksAt (ρ i) ms + tsum ρ rest
  | [], _, _, h => by cases h; rfl
  | (a, n) :: ts, _, _, h => by
    unfold Cube.marksOf at h
    split at h
    rename_i ms rest e
    have ih := marksOf_sound sat e
    have plain : tsum ρ ((a, n) :: ts) = marksAt (ρ i) ms + tsum ρ ((a, n) :: rest) := by
      simp only [tsum, ih]; omega
    split at h
    · rename_i j vs d
      split at h <;> cases h
      · rename_i ij
        cases Nat.eq_of_beq_eq_true ij
        rw [marksAt_cons, tsum, ih, show ρ n = _ from sat.1 n _ d]
        omega
      · exact plain
    · cases h; exact plain

/-- The marks of one cell are bounded together, over the values that it can have. By themselves two of them
could both count, even where no value is in both. -/
def Cube.overAll (c : Cube) : Nat → List (Int × Nat) → Option Int
  | _, [] => some 0
  | 0, _ :: _ => none
  | n + 1, (a, i) :: ts => match nth c.doms i with
    | some (.mark j vs) => match nth c.doms j, c.marksOf j ts with
      | some (.fin us), (ms, rest) => match overBy (fun v => marksAt v ((a, vs) :: ms)) us with
        | some h => match c.overAll n rest with
          | some s => some (h + s)
          | none => none
        | none => none
      | _, _ => none
    | _ => match c.overTerm a i with
      | some h => match c.overAll n ts with
        | some s => some (h + s)
        | none => none
      | none => none

theorem overAll_sound {c : Cube} {ρ} (sat : c.Sat ρ) : ∀ {n ts h}, c.overAll n ts = some h →
    tsum ρ ts ≤ h
  | _, [], _, h => by unfold Cube.overAll at h; cases h; exact Int.le_refl _
  | 0, _ :: _, _, h => by cases h
  | n + 1, (a, i) :: ts, _, h => by
    unfold Cube.overAll at h
    split at h
    · rename_i j vs d
      split at h <;> try contradiction
      rename_i us ms rest k e
      split at h <;> try contradiction
      rename_i b
      split at h <;> cases h
      rename_i e'
      have := overBy_sound (f := fun v => marksAt v ((a, vs) :: ms)) b (sat.1 j _ k)
      simp only [marksAt_cons] at this
      have := overAll_sound sat e'
      rw [tsum, marksOf_sound sat e, show ρ i = _ from sat.1 i _ d]
      omega
    · split at h <;> try contradiction
      rename_i e
      split at h <;> cases h
      rename_i e'
      have := overTerm_sound sat _ e
      have := overAll_sound sat e'
      simp only [tsum]; omega

def Cube.overTerms (c : Cube) (ts : List (Int × Nat)) : Option Int := c.overAll ts.length ts

/-- Walk ascending cells once, keeping the suffix at the current index
for repeated cells. On a mark, let `overAll` group the remaining marks
using the original domains and remaining term count. -/
private def boundsFrom (c : Cube) (off : Nat) (ds : List Dom) : List (Int × Nat) → Option Int
  | [] => some 0
  | (a, i) :: ts =>
    let rest := if off ≤ i then ds.drop (i - off) else c.doms.drop i
    let add := fun (bound : Option Int) => match bound with
      | some h => match boundsFrom c i rest ts with
        | some s => some (h + s)
        | none => none
      | none => none
    match nth rest 0 with
    | some (.mark ..) => c.overAll (ts.length + 1) ((a, i) :: ts)
    | some (.fin vs) => add (tighter (overDomain a vs) (overFacts a i c.facts))
    | _ => add (overFacts a i c.facts)

private def boundScan (c : Cube) := boundsFrom c 0 c.doms

@[csimp] theorem overTerms_scan : @Cube.overTerms = @boundScan := by
  funext c ts
  suffices ∀ off, c.overAll ts.length ts = boundsFrom c off (c.doms.drop off) ts from this 0
  induction ts with
  | nil => intro off; rfl
  | cons t ts ih =>
    obtain ⟨a, i⟩ := t
    intro off
    have rest : (if off ≤ i then (c.doms.drop off).drop (i - off) else c.doms.drop i) =
        c.doms.drop i := by
      split
      · rw [List.drop_drop, show off + (i - off) = i by omega]
      · rfl
    have cell : nth (c.doms.drop i) 0 = nth c.doms i := by
      simp only [nth_get, List.getElem?_drop, Nat.add_zero]
    simp only [List.length_cons, boundsFrom, rest, cell, Cube.overAll, Cube.overTerm, ← ih]
    cases nth c.doms i with
    | none => rfl
    | some d => cases d <;> rfl

theorem overTerms_sound {c : Cube} {ρ} (sat : c.Sat ρ) {ts h} (e : c.overTerms ts = some h) : tsum ρ ts ≤ h :=
  overAll_sound sat e

def sameTerms : List (Int × Nat) → List (Int × Nat) → Bool
  | [], [] => true
  | (a, i) :: ts, (b, j) :: us => Nat.beq i j && (isZero (a - b) && sameTerms ts us)
  | _, _ => false

theorem sameTerms_sound : ∀ {ts us}, sameTerms ts us = true → ts = us
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (a, i) :: ts, (b, j) :: us, h => by
    simp only [sameTerms, Bool.and_eq_true, isZero_iff] at h
    rw [Nat.eq_of_beq_eq_true h.1, show a = b by omega, sameTerms_sound h.2.2]

/-- The cube proves `a`, by an interval bound or from one stored fact with the same terms. -/
def Cube.entails (c : Cube) (a : Atom) : Bool :=
  (match c.overTerms a.ts with | some h => ile (a.k + h) 0 | none => false) ||
    c.facts.any fun f => ile a.k f.k && sameTerms f.ts a.ts

/-- When scanning facts, a different first cell can rule out a match
before we have to compare the signed constants. -/
private def entailsByTerms (c : Cube) (a : Atom) : Bool :=
  (match c.overTerms a.ts with | some h => ile (a.k + h) 0 | none => false) ||
    c.facts.any fun f => sameTerms f.ts a.ts && ile a.k f.k

@[csimp] theorem entails_byTerms : @Cube.entails = @entailsByTerms := by
  funext c a
  simp only [Cube.entails, entailsByTerms, Bool.and_comm]

theorem entails_sound {c : Cube} {a ρ} (sat : c.Sat ρ) (h : c.entails a = true) : a.Holds ρ := by
  simp only [Cube.entails, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, ile_iff] at h
  rcases h with h | ⟨f, m, k, t⟩
  · split at h
    · rename_i s e
      have := overTerms_sound sat e
      have := ile_iff.mp h
      simp only [Atom.Holds, Atom.eval]; omega
    · cases h
  · have := sat.2 f m
    simp only [Atom.Holds, Atom.eval, sameTerms_sound t] at *
    omega

/-- Is `a` at most 0? -/
def Cube.decide (c : Cube) (a : Atom) : Sx Bool :=
  if c.entails a then .ok true else if c.entails a.neg then .ok false else .need (.ask a)

theorem decide_agrees {c : Cube} {a ρ} (sat : c.Sat ρ) :
    Agrees id (.ok (ile (a.eval ρ) 0)) (c.decide a) := by
  unfold Cube.decide
  split
  · rename_i h
    exact congrArg Res.ok (ile_iff.mpr (entails_sound sat h))
  · split
    · rename_i h
      refine congrArg Res.ok ?_
      have := neg_holds.mp (entails_sound sat h)
      cases k : ile (a.eval ρ) 0
      · rfl
      · exact absurd (ile_iff.mp k) this
    · trivial

/-! ## Refutation -/

/-- The sum of the facts, each times its weight. Most entries of a sparse
witness are zero. Skip them before building a scaled form and an addition. -/
def weigh : List Atom → List Nat → Atom
  | _ :: as, 0 :: ws => weigh as ws
  | a :: as, 1 :: ws => a.add (weigh as ws)
  | a :: as, (w + 2) :: ws => (a.scale (Int.ofNat (w + 2))).add (weigh as ws)
  | _, _ => .const 0

theorem weigh_le {ρ} : ∀ {fs ws}, (∀ a ∈ fs, Atom.Holds ρ a) → (weigh fs ws).eval ρ ≤ 0
  | [], _, _ => by simp [weigh, const_eval]
  | _ :: _, [], _ => by simp [weigh, const_eval]
  | a :: as, w :: ws, h => by
    have rest := weigh_le (ws := ws) fun b m => h b (List.mem_cons_of_mem _ m)
    have one := h a List.mem_cons_self
    match w with
    | 0 => exact rest
    | 1 => rw [weigh, add_eval]; exact Int.add_nonpos one rest
    | n + 2 =>
      rw [weigh, add_eval, scale_eval]
      exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (n + 2)) one) rest

/-- The weighted sum of the facts is at least 1 on every cell in its domain. In the plain case the
terms cancel and a positive constant is left. -/
def Cube.refutes (c : Cube) (ws : List Nat) : Bool := c.entails (weigh c.facts ws).neg

theorem farkas {c : Cube} {ws ρ} (h : c.refutes ws = true) : ¬ c.Sat ρ := fun sat =>
  neg_holds.mp (entails_sound sat h) (weigh_le sat.2)

/-! ## Integers in terms -/

/-- A term as a linear form, if it is an integer. -/
def Sv.form (c : Cube) (s : Sv) : Option Atom :=
  match s.head c with
  | .val (.int z) => some (.const z)
  | .lin k ts => some ⟨k, ts⟩
  | .cell i => if c.int i then some ⟨0, [(1, i)]⟩ else none
  | _ => none

theorem form_sound {c : Cube} {ρ s a} (sat : c.Sat ρ) (h : Sv.form c s = some a) :
    s.inst ρ = .int (a.eval ρ) := by
  rw [← head_inst sat]
  unfold Sv.form at h
  split at h
  · rename_i e; cases h; rw [e, const_eval]; rfl
  · rename_i e; cases h; rw [e]; rfl
  · rename_i e
    split at h <;> cases h
    rename_i k
    rw [e]
    simp only [Sv.inst, Atom.eval, tsum]
    rw [int_cell sat k]
    simp [num]
  · cases h

/-- What a term counts for in a linear form, if that is known. A Boolean cell counts as it does in `num`. -/
def Sv.measure (c : Cube) (s : Sv) : Option Atom :=
  match s.head c with
  | .val v => some (.const (num v))
  | .lin k ts => some ⟨k, ts⟩
  | .cell i => some ⟨0, [(1, i)]⟩
  | _ => none

theorem measure_sound {c : Cube} {ρ s a} (sat : c.Sat ρ) (h : Sv.measure c s = some a) :
    num (s.inst ρ) = a.eval ρ := by
  rw [← head_inst sat]
  unfold Sv.measure at h
  split at h <;> cases h
  · rename_i e; rw [e, const_eval]; rfl
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e]; simp [Sv.inst, Atom.eval, tsum]

def Atom.term (a : Atom) : Sv :=
  match a.ts with
  | [] => .val (.int a.k)
  | ts => .lin a.k ts

theorem term_inst {ρ} {a : Atom} : a.term.inst ρ = .int (a.eval ρ) := by
  obtain ⟨k, ts⟩ := a
  cases ts <;> simp [Atom.term, Sv.inst, Atom.eval, tsum]

/-- `a ≤ b` -/
def Cube.le (c : Cube) (a b : Atom) : Sx Bool := c.decide (a.sub b)
/-- `a < b` -/
def Cube.lt (c : Cube) (a b : Atom) : Sx Bool := c.decide ((a.sub b).add (.const 1))

/-- A true comparison of constants already has an interval proof. If
it fails, still consult the facts before trying the complement. -/
@[inline] private def leConstants (c : Cube) (a b : Atom) : Sx Bool :=
  if a.ts.isEmpty && b.ts.isEmpty && decide (a.k ≤ b.k) then .ok true
  else c.decide (a.sub b)

@[csimp] theorem le_constants : @Cube.le = @leConstants := by
  funext c a b
  rcases a with ⟨k, _ | _⟩ <;> rcases b with ⟨l, _ | _⟩ <;> try rfl
  unfold leConstants Cube.le
  split
  · rename_i h
    simp at h
    have bound : c.entails ((Atom.mk k []).sub ⟨l, []⟩) = true := by
      simp [Cube.entails, Cube.overTerms, Cube.overAll, Atom.sub, Atom.add, Atom.scale,
        show isZero (-1) = false from rfl, scaleTerms, addTerms, Int.neg_mul,
        ile_iff.mpr (show k + -l ≤ 0 by omega)]
    simp [Cube.decide, bound]
  · rfl

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem le_agrees {c : Cube} {a b ρ} (sat : c.Sat ρ) :
    Agrees id (.ok (ile (a.eval ρ) (b.eval ρ))) (c.le a b) := by
  have h := decide_agrees (a := a.sub b) sat
  rwa [show ile ((a.sub b).eval ρ) 0 = ile (a.eval ρ) (b.eval ρ) from bool_ext (by
    rw [ile_iff, ile_iff, sub_eval]; omega)] at h

theorem lt_agrees {c : Cube} {a b ρ} (sat : c.Sat ρ) :
    Agrees id (.ok (ilt (a.eval ρ) (b.eval ρ))) (c.lt a b) := by
  have h := decide_agrees (a := (a.sub b).add (.const 1)) sat
  rwa [show ile (((a.sub b).add (.const 1)).eval ρ) 0 = ilt (a.eval ρ) (b.eval ρ) from bool_ext (by
    rw [ile_iff, ilt_iff, add_eval, sub_eval, const_eval]; omega)] at h

/-- The overflow check of `fit`. -/
@[inline] def Cube.fit (c : Cube) (signed : Bool) (w : Nat) (a : Atom) : Sr :=
  (c.le (.const (lowest signed w)) a).bind fun
    | false => .fault
    | true => (c.le a (.const (highest signed w))).bind fun
      | false => .fault
      | true => .ok a.term

theorem fit_agrees {c : Cube} {ρ s w a} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (F0.V11.fit s w (a.eval ρ)) (c.fit s w a) := by
  have lo := le_agrees (a := .const (lowest s w)) (b := a) sat
  have hi := le_agrees (a := a) (b := .const (highest s w)) sat
  rw [const_eval] at lo hi
  unfold Cube.fit F0.V11.fit
  cases p : c.le (.const (lowest s w)) a with
  | fault => rw [p] at lo; cases lo
  | need => trivial
  | ok x =>
    rw [p] at lo
    have lo : ile (lowest s w) (a.eval ρ) = x := Res.ok.inj lo
    cases x with
    | false => simp [Sx.bind, lo, Agrees]
    | true =>
      cases q : c.le a (.const (highest s w)) with
      | fault => rw [q] at hi; cases hi
      | need => trivial
      | ok y =>
        rw [q] at hi
        have hi : ile (a.eval ρ) (highest s w) = y := Res.ok.inj hi
        cases y <;> simp [Sx.bind, lo, hi, Agrees, term_inst]

end F0.V11.Sym
