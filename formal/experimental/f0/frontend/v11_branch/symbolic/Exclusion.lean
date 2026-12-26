import ChoiceCheck

/-! Refute existential choices by showing that the complement of their
target is inductive. It need only contain the refuting start. -/
namespace F0.V11.Exclusion
open Sym BranchInduct BranchRegion

def closed (p : Program) (j : JudgedW) (i : Nat) (s : Sv) (c : Cube) : Sx Bool :=
  (isValue j i false c s).bind fun inside =>
    if inside then (action p.prog p.next c s).bind (allS (isValue j i false c))
    else .ok true

def absent (p : Program) (j : JudgedW) (f : Fam) (i : Nat) (v : V) : Bool :=
  reads j i false v && BranchInduct.check p.prog (closed p j i f.term) deep ⟨f.cube, []⟩

theorem excludes {p f j i v} (cover : BranchInduct.covers p f = true) (r : Reached p v)
    (ok : absent p j f i v = true) : ∀ w, Reaches p v w → ¬ j.Says i w := by
  obtain ⟨start, check⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨safe, shape⟩ := BranchInduct.covers_sound cover
  have keeps {a b} (ha : Reached p a) (edge : b ∈ p.edges a)
      (inside : j.truth i a = .ok false) : j.truth i b = .ok false := by
    obtain ⟨ρ, c, rfl, sat, good⟩ := on_shape check (shape _ ha)
    simp only [closed, Sx.bind] at good
    split at good <;> try contradiction
    rename_i test eq
    obtain ⟨actual, truth, iff⟩ := isValue_sound sat eq
    have falseAt : actual = false := by simpa using truth.symm.trans inside
    rw [ite_eq_left (iff.mpr falseAt)] at good
    split at good <;> try contradiction
    rename_i ws act
    obtain ⟨s, m, rfl⟩ := (edges sat (safe _ ha) act _).mp edge
    obtain ⟨answer, says, value⟩ := isValue_sound sat (allS_mem good s m)
    rw [value.mp rfl] at says
    exact says
  have stays {a w} (path : Reaches p a w) (ra : Reached p a)
      (h : j.truth i a = .ok false) : j.truth i w = .ok false := by
    induction path with
    | here => exact h
    | step edge _ ih => exact ih (.step ra edge) (keeps ra edge h)
  intro w path
  simp [JudgedW.Says, stays path r (reads_sound start)]

/-- Only the starting point of an always obligation is used for refutation.
A missing proof at any other point is inconclusive. -/
def refutes (p : Program) (j : JudgedW) (f : Fam) (v : V) : Branch Nat → Bool
  | .atom i => reads j i false v
  | .and a b => refutes p j f v a || refutes p j f v b
  | .or a b => refutes p j f v a && refutes p j f v b
  | .implies (.atom i) b => reads j i true v && refutes p j f v b
  | .alwaysBranch a | .alwaysWithin _ a => refutes p j f v a
  | .possibly (.atom i) => absent p j f i v
  | .possiblyWithin k (.atom i) => if k = 0 then reads j i false v else absent p j f i v
  | .possiblyNext (.atom i) => (p.edges v).all fun w => w.same v || reads j i false w
  | _ => false

theorem refutes_sound {p f j v} (cover : BranchInduct.covers p f = true) (r : Reached p v)
    (form : Branch Nat) (ok : refutes p j f v form = true) : ¬ form.At p j.Says v := by
  have no {i w} (h : reads j i false w = true) : ¬ j.Says i w := by
    simp [JudgedW.Says, reads_sound h]
  induction form with
  | atom i => exact no ok
  | and a b ia ib =>
    intro h
    rcases (Bool.or_eq_true _ _).mp ok with left | right
    · exact ia left h.1
    · exact ib right h.2
  | or a b ia ib =>
    obtain ⟨left, right⟩ := (Bool.and_eq_true _ _).mp ok
    exact fun h => Or.elim h (ia left) (ib right)
  | implies a b _ ib =>
    cases a <;> simp only [refutes, Bool.and_eq_true, Bool.false_eq_true] at ok
    exact fun h => ib ok.2 (h (reads_sound ok.1))
  | alwaysBranch a ih =>
    exact fun h => ih ok (Branch.alwaysBranch_iff.mp h _ (.here _))
  | alwaysWithin k a ih =>
    obtain ⟨σ, go⟩ := p.onward v
    exact fun h => ih ok (go.from_ ▸ h σ go 0 (Nat.zero_le _))
  | possibly a _ =>
    cases a <;> simp only [refutes, Bool.false_eq_true] at ok
    intro h
    obtain ⟨w, path, yes⟩ := Branch.possibly_iff.mp h
    exact excludes cover r ok w path yes
  | possiblyWithin k a _ =>
    cases a <;> simp only [refutes, Bool.false_eq_true] at ok
    rintro ⟨σ, go, n, cost, yes⟩
    split at ok
    · subst k
      have eq : σ n = v := (changed_none (Nat.eq_zero_of_le_zero cost)).trans go.from_
      exact no ok (eq ▸ yes)
    · exact excludes cover r ok _ (go.reaches n) yes
  | possiblyNext a _ =>
    cases a <;> simp only [refutes, Bool.false_eq_true] at ok
    rintro ⟨w, edge, ne, yes⟩
    rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp ok w edge) with same | bad
    · exact ne (same_iff.mp same)
    · exact no bad yes
  | _ => simp [refutes] at ok

end F0.V11.Exclusion
