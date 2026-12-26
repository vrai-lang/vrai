import LocalChoices

/-! Search each existential under its own source deadline. The proof
reconstructs a progressing continuation through the selected prefix. -/
namespace F0.V11.BoundedChoices
open Sym BranchInduct

def search (p : Program) (c : Cube) (test : Sv → Sx Bool) : Nat → Sv → Sx Bool
  | 0, s => test s
  | n + 1, s => (test s).bind fun found =>
    if found then .ok true else LocalChoices.next p c s (search p c test n)

theorem search_sound {p c ρ test} (sat : Cube.Sat c ρ) (safe : Program.Safe p) :
    ∀ {n s}, Reached p (Sv.inst ρ s) → search p c test n s = .ok true →
    ∃ σ, p.Onward (s.inst ρ) σ ∧ ∃ i, i ≤ n ∧
      ∃ t : Sv, t.inst ρ = σ i ∧ Reached p (t.inst ρ) ∧ test t = .ok true
  | 0, s, r, yes => by
    obtain ⟨σ, go⟩ := p.onward (s.inst ρ)
    exact ⟨σ, go, 0, Nat.le_refl _, s, go.from_.symm, r, yes⟩
  | n + 1, s, r, yes => by
    unfold search Sx.bind at yes
    split at yes <;> try contradiction
    rename_i b eq
    cases b
    · obtain ⟨t, m, _, good⟩ := LocalChoices.next_sound sat (safe _ r) yes
      obtain ⟨σ, go, i, le, hit⟩ := search_sound sat safe (n := n) (.step r m) good
      exact ⟨_, go.cons m, i + 1, Nat.succ_le_succ le, hit⟩
    · obtain ⟨σ, go⟩ := p.onward (s.inst ρ)
      exact ⟨σ, go, 0, Nat.zero_le _, s, go.from_.symm, r, eq⟩

theorem changes_le (σ : Nat → V) (n : Nat) : changed σ 0 n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    rw [changed]
    split <;> omega

def witnesses (p : Program) (j : JudgedW) (c : Cube) (s : Sv) : Branch Nat → Sx Bool
  | .and a b => (witnesses p j c s a).bind fun yes =>
    if yes then witnesses p j c s b else .ok false
  | .possiblyWithin k a =>
    search p c (LocalChoices.supports p j c a) (min k deep) s
  | a => LocalChoices.supports p j c a s

theorem witnesses_sound {p j c ρ s} (sat : Cube.Sat c ρ) (safe : Program.Safe p)
    (r : Reached p (Sv.inst ρ s)) (a : Branch Nat) (yes : witnesses p j c s a = .ok true) :
    a.At p j.Says (s.inst ρ) := by
  induction a with
  | and a b ia ib =>
    simp only [witnesses, Sx.bind] at yes
    split at yes <;> try contradiction
    rename_i pass eq
    cases pass
    · cases yes
    · exact ⟨ia eq, ib yes⟩
  | possiblyWithin k a _ =>
    obtain ⟨σ, go, i, le, t, eq, rt, good⟩ := search_sound sat safe r yes
    refine ⟨σ, go, i, by have := changes_le σ i; omega, ?_⟩
    rw [← eq]
    exact LocalChoices.supports_sound sat safe a rt good
  | _ => exact LocalChoices.supports_sound sat safe _ r yes

end F0.V11.BoundedChoices
