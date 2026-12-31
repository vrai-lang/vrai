import V11OrbitLaws
import V11TemporalCert

/-!
A proposed Loop supplies an initial stem and a nonempty segment (head :: tail).
Its last edge must reach the renamed head. A positive power of the supplied
permutation closes the repeated segment. The goal has its own evaluator:
Symmetric.failure only concerns the program's diagnostic.

Internal only. The inputs are a program and a judged GF atom, with no fairness,
constraints or antecedents. No source setting or property is inferred here.
-/

namespace F0.V11.OrbitLoop

-- Check every real edge, including the one to z. A temporal stutter is
-- insufficient unless the program itself supplies that edge.
def leg (p : Program) (x : V) (xs : List V) (z : V) : Bool :=
  (links z (x :: xs)).all fun e => mem e.2 (p.edges e.1)

variable {p : Program} {s : Shape} {n : Nat} {σ : List Nat}
variable {x y z : V} {xs ys : List V} {l : Loop V}

theorem leg_nil : leg p x [] z = true ↔ z ∈ p.edges x := by
  simp [leg, links, mem_iff]

theorem leg_cons : leg p x (y :: ys) z = true ↔ y ∈ p.edges x ∧ leg p y ys z = true := by
  simp only [leg, links, List.all_cons, Bool.and_eq_true, mem_iff]

theorem join_legs (a : leg p x xs y = true) (b : leg p y ys z = true) :
    leg p x (xs ++ y :: ys) z = true := by
  induction xs generalizing x with
  | nil => exact leg_cons.mpr ⟨leg_nil.mp a, b⟩
  | cons u us ih =>
    obtain ⟨edge, rest⟩ := leg_cons.mp a
    exact leg_cons.mpr ⟨edge, ih rest⟩

theorem rename_leg (sym : Symmetric p n s) (perm : σ.Perm (List.range n))
    (r : Reached p x) (h : leg p x xs z = true) :
    leg p (s.ren (act σ) x) (xs.map (s.ren (act σ))) (s.ren (act σ) z) = true := by
  induction xs generalizing x with
  | nil =>
    exact leg_nil.mpr ((sym.steps σ perm x r _).mpr ⟨z, leg_nil.mp h, rfl⟩)
  | cons u us ih =>
    obtain ⟨edge, rest⟩ := leg_cons.mp h
    exact leg_cons.mpr ⟨(sym.steps σ perm x r _).mpr ⟨u, edge, rfl⟩,
      ih (.step r edge) rest⟩

-- k counts additional copies beyond the original. The endpoint after
-- k + 1 copies is obtained by applying the same permutation k + 1 times.
def power (perm : List Nat) : Nat → List Nat
  | 0 => perm
  | k + 1 => after perm (power perm k)

def extend (ρ : V → V) (seg : Loop V) : Nat → List V
  | 0 => seg.tail
  | k + 1 => seg.tail ++ (seg.head :: extend ρ seg k).map ρ

def expand (sh : Shape) (perm : List Nat) (seg : Loop V) (k : Nat) : Loop V :=
  { seg with tail := extend (sh.ren (act perm)) seg k }

theorem power_perm (q : σ.Perm (List.range n)) (k : Nat) :
    (power σ k).Perm (List.range n) := by
  induction k with
  | zero => exact q
  | succ _ ih => exact after_perm q ih

theorem transported (sym : Symmetric p n s) (q : σ.Perm (List.range n))
    (r : Reached p l.head) (h : leg p l.head l.tail (s.ren (act σ) l.head) = true)
    (k : Nat) :
    leg p l.head (extend (s.ren (act σ)) l k) (s.ren (act (power σ k)) l.head) = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [extend, List.map_cons, power, ren_after (power_perm q k) (sym.fits _ r)]
    exact join_legs h (rename_leg sym q r ih)

def segment (p : Program) (n : Nat) (s : Shape) (σ : List Nat) (l : Loop V) (k : Nat) : Bool :=
  σ.isPerm (List.range n) && decide (power σ k = List.range n) &&
    legal p (l.head :: l.stem.reverse) && leg p l.head l.tail (s.ren (act σ) l.head)

/-- From symmetry and a single checked segment alone, all copies join
and the very last edge targets the original concrete head. -/
theorem closes (sym : Symmetric p n s) {k : Nat} (h : segment p n s σ l k = true) :
    leg p l.head (expand s σ l k).tail l.head = true := by
  simp only [segment, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨perm, back⟩, stem⟩, edges⟩ := h
  have reached := path_reached (legal_sound stem).1
  have full := transported (l := l) sym (List.isPerm_iff.mp perm) reached edges k
  rw [back, ren_range (sym.fits _ reached)] at full
  exact full

-- Replay the concrete result independently. In particular, equality of
-- diagnostics is never used as evidence about the temporal atom.
def answered (j : JudgedT) (i : Nat) (v : V) : Bool :=
  match j.truth i v with
  | .ok _ => true
  | _ => false

def replay (p : Program) (n : Nat) (s : Shape) (j : JudgedT) (i : Nat) (l : Loop V) : Bool :=
  decide (j.form = .always (.eventually (.atom i))) &&
    mem (l.run 0) p.starts &&
    l.states.all (s.fits n) && l.states.all (legal.good' p) &&
    (l.steps.states.all fun e => mem e.2 (p.edges e.1)) &&
    l.stem.all (answered j i) && l.cycle.all fun v => decide (j.truth i v = .ok false)

/-- The caller supplies the total copy count. Zero copies are never a loop. -/
def check (p : Program) (n : Nat) (s : Shape) (j : JudgedT) (i : Nat)
    (σ : List Nat) (l : Loop V) : Nat → Option (Loop V)
  | 0 => none
  | k + 1 =>
    if segment p n s σ l k then
      let out := expand s σ l k
      if replay p n s j i out then some out else none
    else none

structure Concrete (p : Program) (n : Nat) (s : Shape) (j : JudgedT) (i : Nat) (l : Loop V) : Prop where
  behavior : p.Behaves l.run
  edges : ∀ t, l.run (t + 1) ∈ p.edges (l.run t)
  fits : ∀ t, s.fits n (l.run t) = true
  clean : ∀ t, p.diagnostic (l.run t) = .ok none
  defined : ∀ t, ∃ b, j.truth i (l.run t) = .ok b
  misses : ∀ t, l.stem.length ≤ t → j.truth i (l.run t) = .ok false
  formula : j.form = .always (.eventually (.atom i))
  fails : ¬ j.Sat l.run

variable {j : JudgedT} {i : Nat}

theorem answered_sound (h : answered j i x = true) : ∃ b, j.truth i x = .ok b := by
  unfold answered at h
  split at h
  · rename_i b e
    exact ⟨b, e⟩
  · cases h

theorem replay_sound (h : replay p n s j i l = true) : Concrete p n s j i l := by
  simp only [replay, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨form, start⟩, fit⟩, clean⟩, steps⟩, stem⟩, cycle⟩ := h
  have real : ∀ t, l.run (t + 1) ∈ p.edges (l.run t) := by
    intro t
    have edge := steps _ (l.steps.run_mem t)
    rw [Loop.run_steps] at edge
    exact edge
  have late : ∀ t, l.stem.length ≤ t → j.truth i (l.run t) = .ok false :=
    fun _ ht => cycle _ (l.run_late ht)
  refine ⟨⟨start, fun t => .inr (real t)⟩, real, fun t => fit _ (l.run_mem t),
    fun t => good_diagnostic (clean _ (l.run_mem t)), ?_, late, form, ?_⟩
  · intro t
    have member : l.run t ∈ l.stem ++ l.cycle := l.run_mem t
    rcases List.mem_append.mp member with early | recurring
    · exact answered_sound (stem _ early)
    · exact ⟨false, cycle _ recurring⟩
  · intro sat
    simp only [JudgedT.Sat, form, Form.Sat] at sat
    obtain ⟨t, le, yes⟩ := sat l.stem.length (Nat.zero_le _)
    rw [late t le] at yes
    cases yes

/-- The returned lasso refutes the supplied GF atom even if the caller
has no symmetry proof. The proof uses the concrete replay in every case. -/
theorem check_sound {copies : Nat} {out : Loop V}
    (h : check p n s j i σ l copies = some out) : Concrete p n s j i out := by
  cases copies with
  | zero => cases h
  | succ k =>
    simp only [check] at h
    split at h
    · split at h
      · rename_i ok
        cases h
        exact replay_sound ok
      · cases h
    · cases h

end F0.V11.OrbitLoop
