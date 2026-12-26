import QShared

/-!
Relate the discriminator of a record to the presence of a payload.
A certificate lists pairs of cell values excluded at every step. Check each
pair at each start and pull it back through each update. A successor pair
is impossible if it would force some forbidden pair in the predecessor.
-/
namespace F0.V11.QInd
open Sym

abbrev FactPair := (Nat × V) × (Nat × V)
def Free (ps : List FactPair) (ρ : Nat → V) :=
  ∀ x ∈ ps, ρ x.1.1 = x.1.2 → ρ x.2.1 ≠ x.2.2

def old (c : Cube) (x : Nat × V) : Bool := (c.value x.1).any (V.same x.2)

def forces (c : Cube) (a b : Sv) (v w : V) (x : Nat × V) : Bool :=
  old c x || c.equal a (.cell x.1) && v.same x.2 || c.equal b (.cell x.1) && w.same x.2

def disjoint (c : Cube) (a : Sv) (v : V) : Bool :=
  match a.fields c,v with
  | some (i,_),.con j _ => i != j || (a.known c).any (!v.same ·)
  | _,_ => (a.known c).any (!v.same ·)

def exclude (c : Cube) (σ : List Sv) (ps : List FactPair) (x : FactPair) : Bool :=
  match nth σ x.1.1, nth σ x.2.1 with
  | some a, some b =>
    let trigger := forces c a b x.1.2 x.2.2
    disjoint c a x.1.2 || disjoint c b x.2.2 || ps.any fun (u,v) => trigger u && trigger v
  | _,_ => false

def impossible (c : Cube) (ps : List FactPair) : Bool :=
  ps.any fun (x,y) => old c x && old c y

variable {ρ : Nat → V} {c : Cube} {ps : List FactPair} {a b : Sv} {v w : V} {x : Nat × V}

theorem old_sound (sat : c.Sat ρ) (h : old c x = true) : ρ x.1 = x.2 := by
  unfold old at h
  cases e : c.value x.1 <;> rw [e] at h <;> try contradiction
  exact (value_sound sat e).trans (same_iff.mp h).symm

theorem forces_sound (sat : c.Sat ρ) (left : a.inst ρ = v) (right : b.inst ρ = w)
    (h : forces c a b v w x = true) : ρ x.1 = x.2 := by
  simp only [forces, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨eq,s⟩) | ⟨eq,s⟩
  · exact old_sound sat h
  · exact (equal_sound sat eq).symm.trans (left.trans (same_iff.mp s))
  · exact (equal_sound sat eq).symm.trans (right.trans (same_iff.mp s))

theorem known_apart (sat : c.Sat ρ) (h : (a.known c).any (!v.same ·) = true) : a.inst ρ ≠ v := by
  cases e : a.known c <;> rw [e] at h <;> try contradiction
  rw [known_sound sat e]
  intro bad
  subst_vars
  change (!V.same _ _) = true at h
  rw [same_iff.mpr rfl] at h
  contradiction

theorem disjoint_sound (sat : c.Sat ρ) (h : disjoint c a v = true) : a.inst ρ ≠ v := by
  unfold disjoint at h
  split at h
  · rename_i i vs j ws eq
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [fields_sound sat eq]
      intro bad
      simp [(V.con.inj bad).1] at h
    · exact known_apart sat h
  · exact known_apart sat h

theorem exclude_sound {σ : List Sv} {z : FactPair} (sat : c.Sat ρ) (free : Free ps ρ)
    (ok : exclude c σ ps z = true) :
    assign σ ρ z.1.1 = z.1.2 → assign σ ρ z.2.1 ≠ z.2.2 := by
  intro left right
  unfold exclude at ok
  split at ok <;> try contradiction
  rename_i a b ha hb
  simp only [assign, ha, hb] at left right
  rcases Bool.or_eq_true_iff.mp ok with sep | found
  · exact (Bool.or_eq_true_iff.mp sep).elim
      (fun h => disjoint_sound sat h left) (fun h => disjoint_sound sat h right)
  obtain ⟨y,m,pass⟩ := List.any_eq_true.mp found
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp pass
  exact free y m (forces_sound sat left right l) (forces_sound sat left right r)

theorem possible (sat : c.Sat ρ) (free : Free ps ρ) : impossible c ps = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨y,m,pass⟩ := List.any_eq_true.mp h
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp pass
  exact free y m (old_sound sat l) (old_sound sat r)

end F0.V11.QInd
