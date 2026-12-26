import V11Chance

/-!
# Deciding the questions about chances on finite graphs

A certificate gives some of the states a number. Whether a state has one decides the question there, both ways:

- `Draws` (every scheduler has a chance): the goal is at the state, or there is a choice and each has an outcome with a smaller number.
  Without a number the goal is not there, and there is no choice or one with no outcome that has a number.
- `Leads` (some path): the state is a target, or it may go on and some outcome of some choice has a smaller number. Without a
  number neither is so.

`positively_all` is the first with the goal, and `positively_exists` the second. `almost_surely` fails exactly where a path
that has not seen the goal leads to a state without a number of the first kind (a trap).
-/

namespace F0.V11

attribute [local instance] Lean.Grind.Semiring.natCast

section
variable {R : Type} [Numbers R]

theorem mul_pos_ {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Lean.Grind.OrderedRing.mul_pos ha hb

theorem mul_mono {a b c : R} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h hc

theorem zero_lt_one_ : (0 : R) < 1 := Lean.Grind.OrderedRing.zero_lt_one

/-- The smaller one. -/
theorem below_both {a b : R} (ha : 0 < a) (hb : 0 < b) : ∃ d : R, 0 < d ∧ d ≤ a ∧ d ≤ b := by
  by_cases h : a ≤ b
  · exact ⟨a, ha, by grind, h⟩
  · exact ⟨b, hb, by grind, by grind⟩

/-- A list of positive numbers has a positive bound below. -/
theorem below_all : ∀ ps : List R, (∀ p ∈ ps, 0 < p) → ∃ d : R, 0 < d ∧ ∀ p ∈ ps, d ≤ p
  | [], _ => ⟨1, zero_lt_one_, by simp⟩
  | p :: ps, h => by
    obtain ⟨d, hd, le⟩ := below_all ps fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨e, he, a, b⟩ := below_both (h p List.mem_cons_self) hd
    refine ⟨e, he, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact a
    · have := le q hq
      grind

variable {α : Type}

theorem mean_mono {f g : α → R} : ∀ {ps : List R} {os : List α}, (∀ p ∈ ps, 0 < p) → (∀ o ∈ os, f o ≤ g o) →
    mean f ps os ≤ mean g ps os
  | [], _, _, _ => by simp only [mean]; grind
  | _ :: _, [], _, _ => by simp only [mean]; grind
  | p :: ps, o :: os, hp, h => by
    have rest := mean_mono (ps := ps) (os := os) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have pos := hp p List.mem_cons_self
    have here := mul_mono (c := p) (by grind) (h o List.mem_cons_self)
    simp only [mean]
    grind

theorem mean_scale {f : α → R} (c : R) : ∀ (ps : List R) (os : List α), mean (fun o => f o * c) ps os = mean f ps os * c
  | [], _ => by simp only [mean]; grind
  | _ :: _, [] => by simp only [mean]; grind
  | p :: ps, o :: os => by simp only [mean, mean_scale c ps os]; grind

/-- One outcome takes its chance off. -/
theorem mean_drop {f : α → R} {c d : R} (hc : 0 ≤ c) : ∀ {ps : List R} {os : List α}, ps.length = os.length → (∀ p ∈ ps, 0 < p) →
    (∀ p ∈ ps, d ≤ p) → (∀ o ∈ os, f o ≤ 1) → (∃ o ∈ os, f o ≤ 1 - c) → mean f ps os ≤ mean (fun _ => 1) ps os - d * c
  | [], os, len, _, _, _, ⟨o, ho, _⟩ => by cases os <;> simp_all
  | _ :: _, [], len, _, _, _, _ => by simp at len
  | p :: ps, o :: os, len, hp, hd, h, ⟨x, hx, low⟩ => by
    have pos := hp p List.mem_cons_self
    have small := hd p List.mem_cons_self
    have up := h o List.mem_cons_self
    have hp' : ∀ q ∈ ps, 0 < q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have h' : ∀ y ∈ os, f y ≤ 1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [mean]
    rcases List.mem_cons.mp hx with rfl | hx
    · have rest := mean_mono (g := fun _ => (1 : R)) hp' h'
      have here := mul_mono (c := p) (by grind) low
      have gap := mul_mono (c := c) hc small
      grind
    · have rest := mean_drop hc (d := d) (by simpa using len) hp' (fun q hq => hd q (List.mem_cons_of_mem _ hq)) h' ⟨x, hx, low⟩
      have here := mul_mono (c := p) (by grind) up
      grind

/-- One outcome keeps its chance. -/
theorem mean_keep {f : α → R} {c d : R} (hc : 0 ≤ c) : ∀ {ps : List R} {os : List α}, ps.length = os.length → (∀ p ∈ ps, 0 < p) →
    (∀ p ∈ ps, d ≤ p) → (∀ o ∈ os, 0 ≤ f o) → (∃ o ∈ os, c ≤ f o) → d * c ≤ mean f ps os
  | [], os, len, _, _, _, ⟨o, ho, _⟩ => by cases os <;> simp_all
  | _ :: _, [], len, _, _, _, _ => by simp at len
  | p :: ps, o :: os, len, hp, hd, h, ⟨x, hx, low⟩ => by
    have pos := hp p List.mem_cons_self
    have small := hd p List.mem_cons_self
    have up := h o List.mem_cons_self
    have hp' : ∀ q ∈ ps, 0 < q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have h' : ∀ y ∈ os, 0 ≤ f y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [mean]
    rcases List.mem_cons.mp hx with rfl | hx
    · have rest := mean_mono (f := fun _ => (0 : R)) hp' h'
      have none := mean_scale (f := fun _ => (0 : R)) 0 ps os
      have here := mul_mono (c := p) (by grind) low
      have gap := mul_mono (c := c) hc small
      grind
    · have rest := mean_keep hc (d := d) (by simpa using len) hp' (fun q hq => hd q (List.mem_cons_of_mem _ hq)) h' ⟨x, hx, low⟩
      have here := mul_mono (c := p) (by grind) up
      grind

end

/-! ## The certificate -/

section
variable {α : Type} {C : α → List (List α)} {P : α → Prop} {r t : α → Option Nat}

def Draws (C : α → List (List α)) (P : α → Prop) (r : α → Option Nat) (v : α) : Prop :=
  match r v with
  | some n => P v ∨ C v ≠ [] ∧ ∀ os ∈ C v, ∃ o ∈ os, ∃ k, r o = some k ∧ k < n
  | none => ¬ P v ∧ (C v = [] ∨ ∃ os ∈ C v, ∀ o ∈ os, r o = none)

/-- `T` is the target, and `G` says from where a path may go on. -/
def Leads (C : α → List (List α)) (T G : α → Prop) (t : α → Option Nat) (v : α) : Prop :=
  match t v with
  | some n => T v ∨ G v ∧ ∃ os ∈ C v, ∃ o ∈ os, ∃ k, t o = some k ∧ k < n
  | none => ¬ T v ∧ (¬ G v ∨ ∀ os ∈ C v, ∀ o ∈ os, t o = none)

/-- What the proofs need of the reachable states: they are closed under the choices, and finitely many. -/
structure Known (C : α → List (List α)) (I : α → Prop) : Prop where
  closed : ∀ v, I v → ∀ os ∈ C v, ∀ o ∈ os, I o
  finite : ∃ all : List α, ∀ v, I v → v ∈ all

variable {I : α → Prop} {R : Type} [Numbers R] {w : Weights R C} {s : Scheduler C}

/-- One positive number is below every chance at the known states. -/
theorem least_chance (known : Known C I) (w : Weights R C) :
    ∃ d : R, 0 < d ∧ ∀ v, I v → ∀ a os, (C v)[a]? = some os → ∀ p ∈ w.chance v a, d ≤ p := by
  obtain ⟨all, has⟩ := known.finite
  obtain ⟨d, hd, le⟩ := below_all
    (all.flatMap fun v => (List.range (C v).length).flatMap fun a => w.chance v a) (by
      intro p hp
      obtain ⟨v, _, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
      exact w.positive (List.getElem?_eq_getElem (List.mem_range.mp ha)) p hp)
  refine ⟨d, hd, fun v hv a os at_ p hp => le p ?_⟩
  exact List.mem_flatMap.mpr ⟨v, has v hv, List.mem_flatMap.mpr ⟨a,
    List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1, hp⟩⟩

theorem miss_goal {n v past} (h : P v) : miss w s P n v past = 0 := by
  cases n <;> simp [miss, h]

theorem miss_zero {v past} (h : ¬ P v) : miss w s P 0 v past = 1 := by simp [miss, h]

theorem miss_stuck {n v past} (h : ¬ P v) (dead : C v = []) :
    miss w s P (n + 1) v past = miss w s P n v (v :: past) := by
  simp [miss, h, dead]

/-- A step takes the choice that the scheduler picks. -/
theorem miss_step {v past} (h : ¬ P v) (live : C v ≠ []) : ∃ os, os ∈ C v ∧ (C v)[s.pick v past]? = some os ∧
    ∀ n, miss w s P (n + 1) v past = mean (fun o => miss w s P n o (v :: past)) (w.chance v (s.pick v past)) os := by
  have at_ := List.getElem?_eq_getElem (s.enabled v past live)
  exact ⟨_, List.getElem_mem _, at_, fun n => by simp only [miss, h, ite_false, at_]⟩

theorem miss_bounds : ∀ n v past, 0 ≤ miss w s P n v past ∧ miss w s P n v past ≤ 1
  | n, v, past => by
    have one := zero_lt_one_ (R := R)
    by_cases h : P v
    · rw [miss_goal h]; grind
    · cases n with
      | zero => rw [miss_zero h]; grind
      | succ n =>
        by_cases live : C v = []
        · rw [miss_stuck h live]; exact miss_bounds n v _
        · obtain ⟨os, _, at_, e⟩ := miss_step (w := w) (s := s) (past := past) h live
          rw [e]
          have pos := w.positive at_
          have low := mean_mono (os := os) (f := fun _ => (0 : R)) (g := fun o => miss w s P n o (v :: past)) pos fun o _ => (miss_bounds n o _).1
          have up := mean_mono (os := os) (f := fun o => miss w s P n o (v :: past)) (g := fun _ => (1 : R)) pos fun o _ => (miss_bounds n o _).2
          have none := mean_scale (f := fun _ => (0 : R)) 0 (w.chance v (s.pick v past)) os
          rw [w.total at_] at up
          grind

/-- **From a state with a number the goal has a chance, and it is the same one for every scheduler and history.** -/
theorem draws_chance (known : Known C I) (h : ∀ v, I v → Draws C P r v) (w : Weights R C) :
    ∀ b, ∃ c : R, 0 < c ∧ c ≤ 1 ∧ ∀ v n, I v → r v = some n → n ≤ b → ∀ (s : Scheduler C) m past, b ≤ m →
      miss w s P m v past ≤ 1 - c := by
  have one := zero_lt_one_ (R := R)
  obtain ⟨d', hd', least'⟩ := least_chance known w
  obtain ⟨d, hd, le, le1⟩ := below_both hd' one
  have least : ∀ v, I v → ∀ a os, (C v)[a]? = some os → ∀ p ∈ w.chance v a, d ≤ p := fun v hv a os at_ p hp => by
    have := least' v hv a os at_ p hp
    grind
  intro b
  induction b with
  | zero =>
    refine ⟨1, one, by grind, fun v n hv found le s m past _ => ?_⟩
    have e := h v hv
    simp only [Draws, found] at e
    rcases e with goal | ⟨live, each⟩
    · rw [miss_goal goal]; grind
    · obtain ⟨os, hos⟩ := List.exists_mem_of_ne_nil _ live
      obtain ⟨_, _, k, _, lt⟩ := each os hos
      omega
  | succ b ih =>
    obtain ⟨c, hc, c1, ih⟩ := ih
    have pos := mul_pos_ hd hc
    have small := mul_mono (c := c) (by grind) le1
    refine ⟨d * c, pos, by grind, fun v n hv found le s m past long => ?_⟩
    have e := h v hv
    simp only [Draws, found] at e
    by_cases goal : P v
    · rw [miss_goal goal]; grind
    · obtain ⟨live, each⟩ := e.resolve_left goal
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      obtain ⟨os, mem, at_, e⟩ := miss_step (w := w) (s := s) (past := past) goal live
      obtain ⟨o, ho, k, fk, lt⟩ := each os mem
      rw [e]
      have := mean_drop (f := fun o => miss w s P m o (v :: past)) (d := d) (c := c) (by grind) (w.each at_) (w.positive at_)
        (least v hv _ os at_) (fun o _ => (miss_bounds m o _).2)
        ⟨o, ho, ih o k (known.closed v hv os mem o ho) fk (by omega) s m _ (by omega)⟩
      rwa [w.total at_] at this

/-- **If the goal has a chance from each state of a set that is left only by reaching it, missing it for as many steps again takes
the factor again.** -/
theorem miss_again {J : α → Prop} (stays : ∀ v, J v → ¬ P v → ∀ os ∈ C v, ∀ o ∈ os, J o) {B : R} (hB : 0 ≤ B) {k : Nat}
    (all : ∀ v past, J v → miss w s P k v past ≤ B) :
    ∀ n v past, J v → miss w s P (n + k) v past ≤ miss w s P n v past * B
  | 0, v, past, hv => by
    by_cases h : P v
    · rw [miss_goal h, miss_goal h]; grind
    · have := all v past hv
      rw [miss_zero h, Nat.zero_add]; grind
  | n + 1, v, past, hv => by
    by_cases h : P v
    · rw [miss_goal h, miss_goal h]; grind
    · rw [show n + 1 + k = (n + k) + 1 by omega]
      by_cases live : C v = []
      · rw [miss_stuck h live, miss_stuck h live]
        exact miss_again stays hB all n v _ hv
      · obtain ⟨os, mem, at_, e⟩ := miss_step (w := w) (s := s) (past := past) h live
        rw [e, e, ← mean_scale]
        exact mean_mono (w.positive at_) fun o ho => miss_again stays hB all n o _ (stays v hv h os mem o ho)

/-- Powers, without a library for them. -/
def times (q : R) : Nat → R
  | 0 => 1
  | n + 1 => times q n * q

theorem times_pos {q : R} (hq : 0 ≤ q) : ∀ n, 0 ≤ times q n
  | 0 => by have := zero_lt_one_ (R := R); simp only [times]; grind
  | n + 1 => by
    have := mul_mono (c := times q n) (times_pos hq n) hq
    simp only [times]
    grind

/-- Bernoulli's inequality, the other way around. -/
theorem times_small {c : R} (hc : 0 < c) (c1 : c ≤ 1) : ∀ n : Nat, times (1 - c) n * (1 + (n : R) * c) ≤ 1
  | 0 => by simp only [times]; grind
  | n + 1 => by
    have ih := times_small hc c1 n
    have q := times_pos (q := 1 - c) (by grind) n
    have nn : (0 : R) ≤ (n : R) := Lean.Grind.OrderedRing.natCast_nonneg
    have cc := mul_mono (c := c) (by grind) (show (0 : R) ≤ c by grind)
    have ncc := mul_mono nn cc
    have less : (1 - c) * (1 + ((n + 1 : Nat) : R) * c) ≤ 1 + (n : R) * c := by
      rw [Lean.Grind.Semiring.natCast_succ]
      grind
    have := mul_mono q less
    simp only [times]
    grind

/-- A chance below one, taken often enough, is as small as one likes. -/
theorem times_below {c : R} (hc : 0 < c) (c1 : c ≤ 1) (m : Nat) : ∃ n, times (1 - c) n * (m : R) < 1 := by
  obtain ⟨n, big⟩ := Numbers.archimedean ((m : R) / c)
  refine ⟨n, ?_⟩
  have small := times_small hc c1 n
  have q := times_pos (q := 1 - c) (by grind) n
  have one := zero_lt_one_ (R := R)
  have more : (m : R) < (n : R) * c := by
    have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right big hc
    have e : (m : R) / c * c = m := by grind
    grind
  have step := mul_mono q (show (m : R) ≤ (n : R) * c by grind)
  by_cases zero : times (1 - c) n = 0
  · rw [zero]; grind
  · have := mul_pos_ (show 0 < times (1 - c) n by grind) (show (0 : R) < 1 + (n : R) * c - m by grind)
    grind

/-! ## Yes -/

/-- The largest number at a known state. -/
theorem most (known : Known C I) (r : α → Option Nat) : ∃ b, ∀ v n, I v → r v = some n → n ≤ b := by
  obtain ⟨all, has⟩ := known.finite
  have : ∀ all : List α, ∃ b, ∀ v ∈ all, ∀ n, r v = some n → n ≤ b := by
    intro all
    induction all with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + (r x).getD 0, fun v hv n found => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [found]; simp
      · have := hb v hv n found
        omega
  obtain ⟨b, hb⟩ := this all
  exact ⟨b, fun v n hv => hb v (has v hv) n⟩

theorem all_yes (known : Known C I) (h : ∀ v, I v → Draws C P r v) {v} (hv : I v) (num : (r v).isSome) :
    Question.positivelyAll.Always C P v := by
  intro R _ w s
  obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp num
  obtain ⟨c, hc, _, le⟩ := draws_chance known h w n
  have := le v n hv found (Nat.le_refl n) s n [] (Nat.le_refl n)
  exact ⟨n, by grind⟩

/-- A trap that no path reaches before the goal. -/
def Trap (P : α → Prop) (r : α → Option Nat) (C : α → List (List α)) (t : α → Option Nat) : α → Prop :=
  Leads C (fun v => r v = none) (fun v => ¬ P v) t

theorem surely_yes (known : Known C I) (h : ∀ v, I v → Draws C P r v) (g : ∀ v, I v → Trap P r C t v) {v} (hv : I v)
    (none_ : t v = none) : Question.almostSurely.Always C P v := by
  intro R _ w s m _
  obtain ⟨b, hb⟩ := most known r
  obtain ⟨c, hc, c1, le⟩ := draws_chance known h w b
  have safe : ∀ v, I v ∧ t v = none → ∃ n, r v = some n := by
    intro v ⟨hv, none_⟩
    have e := g v hv
    simp only [Trap, Leads, none_] at e
    exact Option.ne_none_iff_exists'.mp e.1
  have stays : ∀ v, (I v ∧ t v = none) → ¬ P v → ∀ os ∈ C v, ∀ o ∈ os, I o ∧ t o = none := by
    intro v ⟨hv, none_⟩ no os hos o ho
    have e := g v hv
    simp only [Trap, Leads, none_] at e
    exact ⟨known.closed v hv os hos o ho, e.2.resolve_left (fun f => f no) os hos o ho⟩
  have round : ∀ v past, I v ∧ t v = none → miss w s P b v past ≤ 1 - c := fun v past hv => by
    obtain ⟨n, found⟩ := safe v hv
    exact le v n hv.1 found (hb v n hv.1 found) s b past (Nat.le_refl b)
  have q : (0 : R) ≤ 1 - c := by grind
  have rounds : ∀ j v past, I v ∧ t v = none → miss w s P (j * b) v past ≤ times (1 - c) j := by
    intro j
    induction j with
    | zero => intro v past _; rw [Nat.zero_mul]; exact (miss_bounds 0 v past).2
    | succ j ih =>
      intro v past hv
      rw [Nat.succ_mul]
      have again := miss_again stays q round (j * b) v past hv
      have := mul_mono q (ih v past hv)
      simp only [times]
      grind
  obtain ⟨j, small⟩ := times_below hc c1 m
  refine ⟨j * b, ?_⟩
  have nn : (0 : R) ≤ (m : R) := Lean.Grind.OrderedRing.natCast_nonneg
  have := mul_mono nn (rounds j v [] ⟨hv, none_⟩)
  grind

/-! ## Schedulers that look at the state alone -/

open Classical in
/-- Pick the first choice for which `good` is true, where there is one. -/
noncomputable def steer (C : α → List (List α)) (good : α → List α → Prop) : Scheduler C where
  pick v _ := if h : ∃ a, ∃ os, (C v)[a]? = some os ∧ good v os then h.choose else 0
  enabled v _ live := by
    split
    · rename_i h
      obtain ⟨os, at_, _⟩ := h.choose_spec
      exact (List.getElem?_eq_some_iff.mp at_).1
    · exact List.length_pos_iff.mpr live

theorem steer_good {good : α → List α → Prop} {v past} (h : ∃ os ∈ C v, good v os) :
    ∃ os, (C v)[(steer C good).pick v past]? = some os ∧ good v os := by
  obtain ⟨os, mem, yes⟩ := h
  obtain ⟨a, at_⟩ := List.getElem?_of_mem mem
  have ex : ∃ a, ∃ os, (C v)[a]? = some os ∧ good v os := ⟨a, os, at_, yes⟩
  simp only [steer, dite_eq_left ex]
  exact ex.choose_spec

theorem exists_yes (known : Known C I) (h : ∀ v, I v → Leads C P (fun _ => True) t v) {v} (hv : I v) (num : (t v).isSome) :
    Question.positivelyExists.Always C P v := by
  intro R _ w
  have one := zero_lt_one_ (R := R)
  let good : α → List α → Prop := fun v os => ∃ o ∈ os, ∃ k n, t v = some n ∧ t o = some k ∧ k < n
  refine ⟨steer C good, ?_⟩
  obtain ⟨d, hd, least⟩ := least_chance known w
  have : ∀ b v n past, I v → t v = some n → n ≤ b → ∃ m, ∃ c : R, 0 < c ∧ miss w (steer C good) P m v past ≤ 1 - c := by
    intro b
    induction b with
    | zero =>
      intro v n past hv found le
      have e := h v hv
      simp only [Leads, found] at e
      rcases e with goal | ⟨_, _, _, _, _, _, _, lt⟩
      · exact ⟨0, 1, one, by rw [miss_goal goal]; grind⟩
      · omega
    | succ b ih =>
      intro v n past hv found le
      have e := h v hv
      simp only [Leads, found] at e
      by_cases goal : P v
      · exact ⟨0, 1, one, by rw [miss_goal goal]; grind⟩
      · obtain ⟨_, os, hos, o, ho, k, fk, lt⟩ := e.resolve_left goal
        obtain ⟨os', at', o', ho', k', n', fn, fk', lt'⟩ := steer_good (past := past) (good := good) ⟨os, hos, o, ho, k, n, found, fk, lt⟩
        cases found.symm.trans fn
        have mem := List.mem_of_getElem? at'
        obtain ⟨m, c, hc, low⟩ := ih o' k' (v :: past) (known.closed v hv os' mem o' ho') fk' (by omega)
        obtain ⟨os'', _, at'', e⟩ := miss_step (w := w) (s := steer C good) (past := past) goal (List.ne_nil_of_mem hos)
        cases at'.symm.trans at''
        refine ⟨m + 1, d * c, mul_pos_ hd hc, ?_⟩
        rw [e]
        have := mean_drop (f := fun o => miss w (steer C good) P m o (v :: past)) (d := d) (c := c) (by grind) (w.each at')
          (w.positive at') (least v hv _ os' at') (fun o _ => (miss_bounds m o _).2) ⟨o', ho', low⟩
        rwa [w.total at'] at this
  obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp num
  obtain ⟨m, c, hc, low⟩ := this n v n [] hv found (Nat.le_refl n)
  exact ⟨m, by grind⟩

/-! ## No -/

/-- What stays in a set without the goal misses it for certain. -/
theorem miss_all {J : α → Prop} (no : ∀ v, J v → ¬ P v)
    (stays : ∀ v past os, J v → (C v)[s.pick v past]? = some os → ∀ o ∈ os, J o) :
    ∀ n v past, J v → miss w s P n v past = 1
  | 0, v, past, hv => miss_zero (no v hv)
  | n + 1, v, past, hv => by
    by_cases live : C v = []
    · rw [miss_stuck (no v hv) live]; exact miss_all no stays n v _ hv
    · obtain ⟨os, _, at_, e⟩ := miss_step (w := w) (s := s) (past := past) (no v hv) live
      rw [e]
      have same := w.total at_
      have low := mean_mono (f := fun _ => (1 : R)) (g := fun o => miss w s P n o (v :: past)) (w.positive at_) fun o ho => by
        rw [miss_all no stays n o _ (stays v past os hv at_ o ho)]; grind
      have up := mean_mono (os := os) (f := fun o => miss w s P n o (v :: past)) (g := fun _ => (1 : R)) (w.positive at_)
        fun o _ => (miss_bounds n o _).2
      grind

theorem exists_no (known : Known C I) (h : ∀ v, I v → Leads C P (fun _ => True) t v) {v} (hv : I v) (none_ : t v = none) :
    Question.positivelyExists.Never C P v := by
  rintro R _ w ⟨s, n, low⟩
  have here : ∀ v, I v ∧ t v = none → ¬ P v ∧ ∀ os ∈ C v, ∀ o ∈ os, t o = none := fun v ⟨hv, none_⟩ => by
    have e := h v hv
    simp only [Leads, none_] at e
    exact ⟨e.1, e.2.resolve_left fun f => f trivial⟩
  have := miss_all (w := w) (s := s) (P := P) (J := fun v => I v ∧ t v = none) (fun v hv => (here v hv).1)
    (fun v past os hv at_ o ho => ⟨known.closed v hv.1 os (List.mem_of_getElem? at_) o ho,
      (here v hv).2 os (List.mem_of_getElem? at_) o ho⟩) n v [] ⟨hv, none_⟩
  grind

theorem all_no (known : Known C I) (h : ∀ v, I v → Draws C P r v) {v} (hv : I v) (none_ : r v = none) :
    Question.positivelyAll.Never C P v := by
  intro R _ w yes
  let good : α → List α → Prop := fun _ os => ∀ o ∈ os, r o = none
  obtain ⟨n, low⟩ := yes (steer C good)
  have here : ∀ v, I v ∧ r v = none → ¬ P v ∧ (C v = [] ∨ ∃ os ∈ C v, ∀ o ∈ os, r o = none) := fun v ⟨hv, none_⟩ => by
    have e := h v hv
    simpa only [Draws, none_] using e
  have := miss_all (w := w) (s := steer C good) (P := P) (J := fun v => I v ∧ r v = none) (fun v hv => (here v hv).1)
    (fun v past os hv at_ o ho => by
      have mem := List.mem_of_getElem? at_
      refine ⟨known.closed v hv.1 os mem o ho, ?_⟩
      obtain ⟨os', at', all⟩ := steer_good (past := past) (good := good)
        ((here v hv).2.resolve_left (List.ne_nil_of_mem mem))
      cases at_.symm.trans at'
      exact all o ho) n v [] ⟨hv, none_⟩
  grind

/-- **A way to a trap that does not pass the goal is taken with a fixed chance**, by a scheduler that then stays in the trap. -/
theorem surely_no (known : Known C I) (h : ∀ v, I v → Draws C P r v) (g : ∀ v, I v → Trap P r C t v) {v} (hv : I v)
    (num : (t v).isSome) : Question.almostSurely.Never C P v := by
  classical
  intro R _ w yes
  have one := zero_lt_one_ (R := R)
  let good : α → List α → Prop := fun v os =>
    if r v = none then ∀ o ∈ os, r o = none else ∃ o ∈ os, ∃ k n, t v = some n ∧ t o = some k ∧ k < n
  let s := steer C good
  have trapped : ∀ v, I v ∧ r v = none → ¬ P v ∧ (C v = [] ∨ ∃ os ∈ C v, ∀ o ∈ os, r o = none) := fun v ⟨hv, none_⟩ => by
    have e := h v hv
    simpa only [Draws, none_] using e
  have stay : ∀ n v past, I v ∧ r v = none → miss w s P n v past = 1 :=
    miss_all (J := fun v => I v ∧ r v = none) (fun v hv => (trapped v hv).1) fun v past os hv at_ o ho => by
      have mem := List.mem_of_getElem? at_
      refine ⟨known.closed v hv.1 os mem o ho, ?_⟩
      obtain ⟨os₁, mem₁, all₁⟩ := (trapped v hv).2.resolve_left (List.ne_nil_of_mem mem)
      obtain ⟨os', at', all⟩ := steer_good (past := past) (good := good) ⟨os₁, mem₁, by simpa only [good, hv.2, ite_true] using all₁⟩
      cases at_.symm.trans at'
      simp only [good, ite_eq_left hv.2] at all
      exact all o ho
  obtain ⟨d', hd', least'⟩ := least_chance known w
  obtain ⟨d, hd, le, le1⟩ := below_both hd' one
  have least : ∀ v, I v → ∀ a os, (C v)[a]? = some os → ∀ p ∈ w.chance v a, d ≤ p := fun v hv a os at_ p hp => by
    have := least' v hv a os at_ p hp
    grind
  have way : ∀ b, ∃ c : R, 0 < c ∧ c ≤ 1 ∧ ∀ v n, I v → t v = some n → n ≤ b → ∀ m past, c ≤ miss w s P m v past := by
    intro b
    induction b with
    | zero =>
      refine ⟨1, one, by grind, fun v n hv found le m past => ?_⟩
      have e := g v hv
      simp only [Trap, Leads, found] at e
      rcases e with trap | ⟨_, _, _, _, _, _, _, lt⟩
      · rw [stay m v past ⟨hv, trap⟩]; grind
      · omega
    | succ b ih =>
      obtain ⟨c, hc, c1, ih⟩ := ih
      have small := mul_mono (c := c) (by grind) le1
      refine ⟨d * c, mul_pos_ hd hc, by grind, fun v n hv found le m past => ?_⟩
      have e := g v hv
      simp only [Trap, Leads, found] at e
      by_cases trap : r v = none
      · rw [stay m v past ⟨hv, trap⟩]; grind
      · obtain ⟨no, os, hos, o, ho, k, fk, lt⟩ := e.resolve_left trap
        cases m with
        | zero => rw [miss_zero no]; grind
        | succ m =>
          obtain ⟨os', at', yes'⟩ := steer_good (past := past) (good := good) ⟨os, hos, by
            simp only [good, trap, ite_false]; exact ⟨o, ho, k, n, found, fk, lt⟩⟩
          simp only [good, trap, ite_false] at yes'
          obtain ⟨o', ho', k', n', fn, fk', lt'⟩ := yes'
          cases found.symm.trans fn
          have mem := List.mem_of_getElem? at'
          obtain ⟨os'', _, at'', e⟩ := miss_step (w := w) (s := s) (past := past) no (List.ne_nil_of_mem hos)
          cases at'.symm.trans at''
          rw [e]
          exact mean_keep (by grind) (w.each at') (w.positive at') (least v hv _ os' at') (fun o _ => (miss_bounds m o _).1)
            ⟨o', ho', ih o' k' (known.closed v hv os' mem o' ho') fk' (by omega) m _⟩
  obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp num
  obtain ⟨c, hc, _, low⟩ := way n
  obtain ⟨m, big⟩ := Numbers.archimedean (1 / c)
  have big : (1 : R) < (m : R) * c := by
    have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right big hc
    have e : (1 : R) / c * c = 1 := by grind
    grind
  have m1 : 1 ≤ m := by
    cases m with
    | zero => rw [Lean.Grind.Semiring.natCast_zero] at big; grind
    | succ m => omega
  obtain ⟨k, small⟩ := yes s m m1
  have nn : (0 : R) ≤ (m : R) := Lean.Grind.OrderedRing.natCast_nonneg
  have := mul_mono nn (low v n hv found (Nat.le_refl n) k [])
  grind

end

end F0.V11
