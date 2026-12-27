import FamilyRows

/-!
# How many workers an expression needs

`Seen` carries the witnesses that a view must keep. Boolean expressions can
have different bounds for true, false and failed evaluations. For sets
we will need separate witnesses for individual membership tests.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

set_option linter.unusedSectionVars false
variable [Elems]

/-! ## Numbers of atoms -/

/-- How many atoms it takes to see that a Boolean is true, that it is false, and that it has no value. `none` says
that this cannot happen. -/
structure Wd where
  t : Option Nat
  f : Option Nat
  x : Nat

def Wd.lim (w : Wd) : Res V → Option Nat
  | .ok (.bool true) => w.t
  | .ok (.bool false) => w.f
  | _ => some w.x

def lplus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def lmax : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a

/-- `a` is no more than `b`. -/
def Most (a b : Option Nat) : Prop := ∀ k, a = some k → ∃ m, b = some m ∧ k ≤ m

theorem Most.refl (a) : Most a a := fun k h => ⟨k, h, Nat.le_refl k⟩
theorem Most.trans {a b c} (h : Most a b) (k : Most b c) : Most a c := fun n e => by
  obtain ⟨m, e, l⟩ := h n e
  obtain ⟨o, e, l'⟩ := k m e
  exact ⟨o, e, Nat.le_trans l l'⟩
theorem Most.left {a b} : Most a (lmax a b) := by
  rintro k rfl
  cases b <;> simp [lmax] <;> omega
theorem Most.right {a b} : Most b (lmax a b) := by
  rintro k rfl
  cases a <;> simp [lmax] <;> omega
theorem Most.nat {a b : Nat} (h : a ≤ b) : Most (some a) (some b) := by
  rintro k ⟨⟩
  exact ⟨b, rfl, h⟩

/-- `Q` holds of each view that keeps certain atoms, at most `l` of them. -/
def Seen (N : Nat) (Γ : List Sh) (env : List V) (l : Option Nat) (Q : List Nat → List V → Prop) : Prop :=
  ∃ (k : Nat) (W : List Nat), l = some k ∧ (W.length ≤ k ∧ ∀ i ∈ W, i < N) ∧ ∀ is, Win N is → (∀ i ∈ W, i ∈ is) → ∀ env', RelAll N is Γ env env' → Q is env'

section
variable {N : Nat} {Γ : List Sh} {env : List V} {l m : Option Nat} {P Q R : List Nat → List V → Prop}

theorem Seen.mono (h : Seen N Γ env l P) (le : Most l m) (k : ∀ is env', Win N is → RelAll N is Γ env env' → P is env' → Q is env') :
    Seen N Γ env m Q := by
  obtain ⟨n, W, e, len, h⟩ := h
  obtain ⟨n', e', le⟩ := le n e
  exact ⟨n', W, e', ⟨Nat.le_trans len.1 le, len.2⟩, fun is w sub env' r => k is env' w r (h is w sub env' r)⟩

theorem Seen.both (h : Seen N Γ env l P) (h' : Seen N Γ env m Q)
    (k : ∀ is env', Win N is → RelAll N is Γ env env' → P is env' → Q is env' → R is env') : Seen N Γ env (lplus l m) R := by
  obtain ⟨a, W, rfl, len, h⟩ := h
  obtain ⟨b, W', rfl, len', h'⟩ := h'
  refine ⟨a + b, W ++ W', rfl, ⟨by rw [List.length_append]; have := len.1; have := len'.1; omega, fun i hi =>
    (List.mem_append.mp hi).elim (len.2 i) (len'.2 i)⟩, fun is w sub env' r => ?_⟩
  exact k is env' w r (h is w (fun i hi => sub i (List.mem_append_left _ hi)) env' r)
    (h' is w (fun i hi => sub i (List.mem_append_right _ hi)) env' r)

theorem Seen.always {k} (h : ∀ is env', Win N is → RelAll N is Γ env env' → Q is env') : Seen N Γ env (some k) Q :=
  ⟨k, [], rfl, ⟨Nat.zero_le _, fun _ h => by cases h⟩, fun is w _ env' r => h is env' w r⟩

/-- Keep one more atom, and see what is true of it. -/
theorem Seen.keep {i k} (hi : i < N) (h : Seen N (.atom :: Γ) (atomV i :: env) (some k) P)
    (go : ∀ is env' j, Win N is → RelAll N is Γ env env' → is[j]? = some i → P is (atomV j :: env') → Q is env') :
    Seen N Γ env (some (k + 1)) Q := by
  obtain ⟨a, W, ⟨⟩, len, h⟩ := h
  refine ⟨_, i :: W, rfl, ⟨by simpa using len.1, fun j hj => (List.mem_cons.mp hj).elim (· ▸ hi) (len.2 j)⟩, fun is w sub env' r => ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (sub i (by simp))
  refine go is env' j w r hj (h is w (fun i hi => sub i (List.mem_cons_of_mem _ hi)) _ ?_)
  exact ⟨_, _, _, _, rfl, rfl, ⟨j, i, hj, rfl, rfl⟩, r⟩
end

def infs (i : Core → Option Sh) : List Core → Option (List Sh)
  | [] => some []
  | e :: es => match i e, infs i es with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- The programs of a family: one text, filled with each number of atoms. -/
structure Text (P : Nat → Prog) (fs : List Core) : Prop where
  funcs : ∀ N, (P N).funcs = fills N fs

theorem nth_fills {N f b} : ∀ {fs : List Core}, nth fs f = some b → nth (fills N fs) f = some (fill N b)
  | [], h => by cases h
  | e :: es, h => by
    cases f with
    | zero => cases h; rfl
    | succ f => exact nth_fills (fs := es) h

theorem infs_values {N is} {p q : Prog} (W : Win N is) {n Γ k env env'} (le : n ≤ k) (R : RelAll N is Γ env env') :
    ∀ {es ss}, infs (inf n Γ) es = some ss →
      ∃ vs ws, evals (eval p k env) (fills N es) = .ok vs ∧
        evals (eval q k env') (fills is.length es) = .ok ws ∧ RelAll N is ss vs ws
  | [], _, h => by cases h; exact ⟨[], [], rfl, rfl, rfl, rfl⟩
  | e :: es, ss, h => by
    unfold infs at h
    split at h <;> cases h
    rename_i e1 e2
    obtain ⟨v, w, a, b, r⟩ := inf_values (p := p) (q := q) W e1 k le env env' R
    obtain ⟨vs, ws, c, d, rs⟩ := infs_values (p := p) (q := q) W le R e2
    rw [fills, fills, evals_cons, evals_cons, a, b, c, d]
    exact ⟨_, _, rfl, rfl, v, w, vs, ws, rfl, rfl, r, rs⟩

theorem infs_rel {N is} {p q : Prog} (W : Win N is) {n Γ k env env'} (le : n ≤ k) (R : RelAll N is Γ env env')
    {es ss} (h : infs (inf n Γ) es = some ss) :
    SameR (RelAll N is ss) (evals (eval p k env) (fills N es)) (evals (eval q k env') (fills is.length es)) := by
  obtain ⟨vs, ws, a, b, r⟩ := infs_values (p := p) (q := q) W le R h
  rw [a, b]
  exact r

end F0.V11.Family
