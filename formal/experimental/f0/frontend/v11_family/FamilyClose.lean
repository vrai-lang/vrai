import FamilyPath
import FamilySafe

/-!
# Certificates, and safety from them

An obligation is a list of formulas about a state and some names that is to contradict itself. A certificate (`Cert`) shows that it does, with
five moves: take the atom that an `ex` promises, use an `all` at a name, split on two names being the same, split on an `or`, and see that
the formulas at hand contradict each other. No move goes through the constructors of a cell, and none through the atoms. So
no certificate lists states, and its size says nothing about `N`.

Who writes a certificate does not matter: `closed` checks it, and `closed_sound` says that no number of atoms, no state and no atoms
for the names satisfy the formulas.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

inductive Cert where
  | take (h : Nat) (c : Cert)
  | use (h j : Nat) (c : Cert)
  | same (i j : Nat) (yes no : Cert)
  | split (h : Nat) (left right : Cert)
  | absurd

/-! ## Contradictions -/

def kindAt : Kd → List Nat → Option Kd
  | k, [] => some k
  | .struct ks, i :: path => match nth ks i with
    | some k => kindAt k path
    | none => none
  | _, _ => none

/-- How many constructors a cell has. -/
def Cell.size (S : Kd) (c : Cell) : Option Nat := match kindAt S c.path, c.key with
  | some (.enum n), none | some (.map (.enum n)), some _ => some n
  | some .bool, none | some (.map .bool), some _ => some 2
  | _, _ => none

/-- One name for each class of names that are the same atom. -/
def reps : List Hyp → Nat → Nat
  | [], k => k
  | h :: hs, k => match h.form with
    | .same i j => if Nat.beq (reps hs k) (reps hs (look h.names j)) then reps hs (look h.names i) else reps hs k
    | _ => reps hs k

def eqs : List Nat → List Nat → Bool
  | [], [] => true
  | a :: xs, b :: ys => Nat.beq a b && eqs xs ys
  | _, _ => false

/-- The same cell, where `σ` and `τ` say what the names of each are. -/
def Cell.meets (r : Nat → Nat) (σ τ : List Nat) (c c' : Cell) : Bool := eqs c.path c'.path && match c.key, c'.key with
  | none, none => true
  | some k, some k' => Nat.beq (r (look σ k)) (r (look τ k'))
  | _, _ => false

/-- The formula says that the cell is not of constructor `t`. -/
def Hyp.bars (r : Nat → Nat) (σ : List Nat) (c : Cell) (t : Nat) (h : Hyp) : Bool := match h.form with
  | .mem c' ts => c.meets r σ h.names c' && !has t ts
  | .non c' ts => c.meets r σ h.names c' && has t ts
  | _ => false

def Hyp.clash (S : Kd) (r : Nat → Nat) (hs : List Hyp) (h : Hyp) : Bool := match h.form with
  | .ff => true
  | .diff i j => Nat.beq (r (look h.names i)) (r (look h.names j))
  | .mem c _ | .non c _ => match c.size S with
    | some n => (List.range n).all fun t => hs.any (Hyp.bars r h.names c t)
    | none => false
  | _ => false

def clashing (S : Kd) (hs : List Hyp) : Bool := hs.any (Hyp.clash S (reps hs) hs)

/-- Every `and` taken apart. -/
def flat (σ : List Nat) : Form → List Hyp
  | .and a b => flat σ a ++ flat σ b
  | .tt => []
  | f => [⟨σ, f⟩]

/-- `m` is the number of names. -/
def closed (S : Kd) : Cert → Nat → List Hyp → Bool
  | .take h c, m, hs => match nth hs h with
    | some ⟨σ, .ex f⟩ => closed S c (m + 1) (hs ++ flat (σ ++ [m]) f)
    | _ => false
  | .use h j c, m, hs => match nth hs h with
    | some ⟨σ, .all f⟩ => Nat.blt j m && closed S c m (hs ++ flat (σ ++ [j]) f)
    | _ => false
  | .same i j a b, m, hs => Nat.blt i m && Nat.blt j m && closed S a m (hs ++ [⟨[i, j], .same 0 1⟩]) &&
      closed S b m (hs ++ [⟨[i, j], .diff 0 1⟩])
  | .split h a b, m, hs => match nth hs h with
    | some ⟨σ, .or f g⟩ => closed S a m (hs ++ flat σ f) && closed S b m (hs ++ flat σ g)
    | _ => false
  | .absurd, _, hs => clashing S hs

/-! ## It is sound -/

section
variable {N : Nat} {S : Kd} {v : V} {ν : Nat → Nat}

theorem nth_mem {α} : ∀ {xs : List α} {i x}, nth xs i = some x → x ∈ xs
  | [], _, _, h => by cases h
  | y :: ys, i, x, h => by
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (nth_mem (i := i) h)

theorem kindAt_is : ∀ {path : List Nat} {S k : Kd} {v}, kindAt S path = some k → Is N S v → Is N k (follow path v)
  | [], S, _, _, h, i => by cases S <;> cases h <;> exact i
  | j :: path, S, _, _, h, i => by
    cases S <;> try cases h
    unfold kindAt at h
    split at h <;> try cases h
    rename_i e
    obtain ⟨vs, rfl, i⟩ := i
    obtain ⟨w, e, i⟩ := isAll_nth i e
    simp only [follow, e]
    exact kindAt_is h i

theorem size_sound (s : Is N S v) (B : ∀ k, ν k < N) {c : Cell} {n} (h : c.size S = some n) : tag (c.val ν v) < n := by
  obtain ⟨path, key⟩ := c
  unfold Cell.size at h
  have at_ : ∀ {k}, kindAt S path = some (.map k) → ∀ j, Is N k (Cell.val ν v ⟨path, some j⟩) := fun {k} e j => by
    obtain ⟨g, f, i⟩ := kindAt_is e s
    simp only [Cell.val, f, tab_from, find_tab (Nat.zero_le (ν j)) (by have := B j; omega : ν j < 0 + N), Option.getD]
    exact i _ (B j)
  have two : ∀ b : Bool, tag (.bool b) < 2 := fun b => by cases b <;> decide
  cases key with
  | none =>
    dsimp only at h
    split at h <;> cases h
    · rename_i _ e
      obtain ⟨t, l, f⟩ := kindAt_is e s
      simp only [Cell.val, f, tag]
      exact l
    · rename_i c _; cases c
    · rename_i e _
      obtain ⟨b, f⟩ := kindAt_is e s
      simp only [Cell.val, f]
      exact two b
    · rename_i c; cases c
  | some j =>
    dsimp only at h
    split at h <;> cases h
    · rename_i c _; cases c
    · rename_i _ e
      obtain ⟨t, l, f⟩ := at_ e j
      rw [f]
      exact l
    · rename_i c; cases c
    · rename_i e _
      obtain ⟨b, f⟩ := at_ e j
      rw [f]
      exact two b

theorem reps_sound : ∀ {hs : List Hyp}, (∀ h ∈ hs, h.holds N v ν) → ∀ k, ν (reps hs k) = ν k
  | [], _, _ => rfl
  | ⟨σ, f⟩ :: hs, a, k => by
    have ih := reps_sound (hs := hs) fun h m => a h (List.mem_cons_of_mem _ m)
    have own := a _ List.mem_cons_self
    unfold reps
    split
    · rename_i i j e
      dsimp only at e
      subst e
      have own : ν (look σ i) = ν (look σ j) := own
      split
      · rename_i c
        rw [ih, own, ← ih (look σ j), ← Nat.beq_eq.mp c, ih]
      · exact ih k
    · exact ih k

theorem eqs_sound : ∀ {xs ys}, eqs xs ys = true → xs = ys
  | [], ys, h => by cases ys <;> first | rfl | cases h
  | a :: xs, ys, h => by
    cases ys with
    | nil => cases h
    | cons b ys =>
      have h := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp h.1, eqs_sound h.2]

theorem meets_sound {r : Nat → Nat} (R : ∀ k, ν (r k) = ν k) {σ τ} {c c' : Cell} (h : c.meets r σ τ c' = true) :
    c.val (fun k => ν (look σ k)) v = c'.val (fun k => ν (look τ k)) v := by
  obtain ⟨path, key⟩ := c
  obtain ⟨path', key'⟩ := c'
  have h' := Bool.and_eq_true_iff.mp h
  cases eqs_sound h'.1
  cases key with
  | none =>
    cases key' with
    | none => rfl
    | some => cases h'.2
  | some k =>
    cases key' with
    | none => cases h'.2
    | some k' =>
      have : ν (look σ k) = ν (look τ k') := by rw [← R, Nat.beq_eq.mp h'.2, R]
      simp only [Cell.val, this]

theorem bars_sound {r : Nat → Nat} (R : ∀ k, ν (r k) = ν k) {σ c t} {h : Hyp} (b : h.bars r σ c t = true) (a : h.holds N v ν) :
    tag (c.val (fun k => ν (look σ k)) v) ≠ t := by
  obtain ⟨τ, f⟩ := h
  unfold Hyp.bars at b
  rintro rfl
  split at b
  · rename_i e
    dsimp only at e
    subst e
    have b := Bool.and_eq_true_iff.mp b
    have a : has (tag _) _ = true := a
    rw [meets_sound R b.1, a] at b
    cases b.2
  · rename_i e
    dsimp only at e
    subst e
    have b := Bool.and_eq_true_iff.mp b
    have a : has (tag _) _ = false := a
    rw [meets_sound R b.1, a] at b
    cases b.2
  · cases b

theorem clashing_sound (s : Is N S v) (B : ∀ k, ν k < N) {hs : List Hyp} (h : clashing S hs = true) (a : ∀ h ∈ hs, h.holds N v ν) : False := by
  obtain ⟨⟨σ, f⟩, m, h⟩ := List.any_eq_true.mp h
  have R := reps_sound a
  have own := a _ m
  have cell : ∀ {c : Cell}, (match c.size S with
      | some n => (List.range n).all fun t => hs.any (Hyp.bars (reps hs) σ c t)
      | none => false) = true → False := fun {c} h => by
    split at h
    · rename_i n e
      have l := size_sound (ν := fun k => ν (look σ k)) s (fun k => B _) e
      obtain ⟨h', m', b⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr l))
      exact bars_sound R b (a h' m') rfl
    · cases h
  unfold Hyp.clash at h
  split at h
  · rename_i e; dsimp only at e; subst e; exact own
  · rename_i i j e
    dsimp only at e
    subst e
    have own : ν (look σ i) ≠ ν (look σ j) := own
    exact own (by rw [← R, Nat.beq_eq.mp h, R])
  · exact cell h
  · exact cell h
  · cases h

theorem flat_holds {σ} : ∀ {f : Form}, Hyp.holds N v ν ⟨σ, f⟩ → ∀ h ∈ flat σ f, h.holds N v ν
  | .and a b, h, x, m => (List.mem_append.mp m).elim (flat_holds (f := a) h.1 x) (flat_holds (f := b) h.2 x)
  | .tt, _, _, m => by cases m
  | .ff, h, x, m | .mem _ _, h, x, m | .non _ _, h, x, m | .same _ _, h, x, m | .diff _ _, h, x, m | .or _ _, h, x, m | .all _, h, x, m
  | .ex _, h, x, m => by cases List.mem_singleton.mp m; exact h

theorem flat_names {σ} : ∀ {f : Form}, ∀ h ∈ flat σ f, h.names = σ
  | .and a b, x, m => (List.mem_append.mp m).elim (flat_names (f := a) x) (flat_names (f := b) x)
  | .tt, _, m => by cases m
  | .ff, x, m | .mem _ _, x, m | .non _ _, x, m | .same _ _, x, m | .diff _ _, x, m | .or _ _, x, m | .all _, x, m
  | .ex _, x, m => by cases List.mem_singleton.mp m; rfl

theorem look_snoc : ∀ {σ : List Nat} {j k}, look (σ ++ [j]) k = if k = σ.length then j else look σ k
  | [], j, k => by cases k <;> simp [look, nth]
  | s :: σ, j, k => by
    cases k with
    | zero => simp [look, nth]
    | succ k => simpa [look, nth] using look_snoc (σ := σ) (j := j) (k := k)

/-- The formulas speak of the first `m` names only. -/
def Fit (m : Nat) (hs : List Hyp) : Prop := ∀ h ∈ hs, ∀ k, look h.names k < m

theorem Fit.append {m hs ks} (a : Fit m hs) (b : Fit m ks) : Fit m (hs ++ ks) := fun h i => (List.mem_append.mp i).elim (a h) (b h)

theorem Fit.flat {m σ f} (h : ∀ k, look σ k < m) : Fit m (flat σ f) := fun x i k => by rw [flat_names x i]; exact h k

theorem both_hold {hs ks : List Hyp} (a : ∀ h ∈ hs, h.holds N v ν) (b : ∀ h ∈ ks, h.holds N v ν) : ∀ h ∈ hs ++ ks, h.holds N v ν :=
  fun h i => (List.mem_append.mp i).elim (a h) (b h)

theorem closed_sound (s : Is N S v) : ∀ {c : Cert} {m hs} {ν : Nat → Nat}, closed S c m hs = true → 0 < m → Fit m hs → (∀ k, ν k < N) →
    (∀ h ∈ hs, h.holds N v ν) → False
  | .absurd, _, _, _, h, _, _, B, a => clashing_sound s B h a
  | .take i c, m, hs, ν, h, pos, F, B, a => by
    unfold closed at h
    split at h <;> try cases h
    rename_i σ f e
    have mem := nth_mem e
    obtain ⟨j, l, own⟩ := a _ mem
    have keep : ∀ x ∈ hs, x.holds N v (Family.bind ν m j) := fun x i => by
      have : (fun k => Family.bind ν m j (look x.names k)) = fun k => ν (look x.names k) := by
        funext k
        exact ite_eq_right (Nat.ne_of_lt (F x i k))
      unfold Hyp.holds
      rw [this]
      exact a x i
    have new : Hyp.holds N v (Family.bind ν m j) ⟨σ ++ [m], f⟩ := by
      unfold Hyp.holds
      dsimp only
      rw [List.length_append]
      have : (fun k => Family.bind ν m j (look (σ ++ [m]) k)) = Family.bind (fun k => ν (look σ k)) σ.length j := by
        funext k
        rw [look_snoc]
        unfold Family.bind
        by_cases c : k = σ.length
        · simp [c]
        · simp only [c, ite_false]
          exact ite_eq_right (Nat.ne_of_lt (F _ mem k))
      rw [this]
      exact own
    refine closed_sound s h (Nat.succ_pos m) (Fit.append (fun x i k => Nat.lt_succ_of_lt (F x i k)) (.flat fun k => ?_)) (fun k => ?_)
      (both_hold keep (flat_holds new))
    · rw [look_snoc]
      split
      · exact Nat.lt_succ_self m
      · exact Nat.lt_succ_of_lt (F _ mem k)
    · unfold Family.bind
      split
      · exact l
      · exact B k
  | .use i j c, m, hs, ν, h, pos, F, B, a => by
    unfold closed at h
    split at h <;> try cases h
    rename_i σ f e
    have h := Bool.and_eq_true_iff.mp h
    have mem := nth_mem e
    have own := a _ mem (ν j) (B j)
    have new : Hyp.holds N v ν ⟨σ ++ [j], f⟩ := by
      unfold Hyp.holds
      dsimp only
      rw [List.length_append]
      have : (fun k => ν (look (σ ++ [j]) k)) = Family.bind (fun k => ν (look σ k)) σ.length (ν j) := by
        funext k
        rw [look_snoc]
        unfold Family.bind
        split <;> rfl
      rw [this]
      exact own
    refine closed_sound s h.2 pos (F.append (.flat fun k => ?_)) B (both_hold a (flat_holds new))
    rw [look_snoc]
    split
    · exact Nat.blt_eq.mp h.1
    · exact F _ mem k
  | .same i j c d, m, hs, ν, h, pos, F, B, a => by
    simp only [closed, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hi, hj⟩, hc⟩, hd⟩ := h
    have F' : ∀ f, Fit m (hs ++ [⟨[i, j], f⟩]) := fun f => F.append fun x mx k => by
      cases List.mem_singleton.mp mx
      match k with
      | 0 => exact Nat.blt_eq.mp hi
      | 1 => exact Nat.blt_eq.mp hj
      | _ + 2 => exact pos
    by_cases q : ν i = ν j
    · exact closed_sound s hc pos (F' _) B (both_hold a fun x mx => by cases List.mem_singleton.mp mx; exact q)
    · exact closed_sound s hd pos (F' _) B (both_hold a fun x mx => by cases List.mem_singleton.mp mx; exact q)
  | .split i c d, m, hs, ν, h, pos, F, B, a => by
    unfold closed at h
    split at h <;> try cases h
    rename_i σ f g e
    have h := Bool.and_eq_true_iff.mp h
    have mem := nth_mem e
    rcases a _ mem with own | own
    · exact closed_sound s h.1 pos (F.append (.flat (F _ mem))) B (both_hold a (flat_holds own))
    · exact closed_sound s h.2 pos (F.append (.flat (F _ mem))) B (both_hold a (flat_holds own))
end

end F0.V11.Family
