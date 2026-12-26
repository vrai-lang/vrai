import RegionCheck

/-! A sufficient check on a symbolic state. Each existential can choose its
own move. A failed attempt says nothing about the truth of the formula. -/
namespace F0.V11.LocalChoices
open Sym BranchInduct BranchRegion

def next (p : Program) (c : Cube) (s : Sv) (test : Sv → Sx Bool) : Sx Bool :=
  (action p.prog p.next c s).bind fun ws => choose (another c s test) ws

def near (p : Program) (c : Cube) (s : Sv) (move : Bool) (test : Sv → Sx Bool) : Sx Bool :=
  (test s).bind fun b => if b then .ok true else if move then next p c s test else .ok false

theorem next_sound {p : Program} {s : Sv} {c ρ test} (sat : Cube.Sat c ρ)
    (good : p.diagnostic (s.inst ρ) = .ok none) (ok : next p c s test = .ok true) :
    ∃ t : Sv, t.inst ρ ∈ p.edges (s.inst ρ) ∧ t.inst ρ ≠ s.inst ρ ∧ test t = .ok true := by
  unfold next Sx.bind at ok
  split at ok <;> try contradiction
  rename_i ws act
  obtain ⟨t, m, selected⟩ := choose_sound ok
  exact ⟨t, (edges sat good act _).mpr ⟨t, m, rfl⟩, another_sound sat selected⟩

theorem near_sound {p : Program} {s : Sv} {c ρ move test} (sat : Cube.Sat c ρ)
    (good : p.diagnostic (s.inst ρ) = .ok none) (ok : near p c s move test = .ok true) :
    test s = .ok true ∨ (move = true ∧ ∃ t : Sv, t.inst ρ ∈ p.edges (s.inst ρ) ∧
        t.inst ρ ≠ s.inst ρ ∧ test t = .ok true) := by
  unfold near Sx.bind at ok
  split at ok <;> try contradiction
  rename_i b eq
  cases b
  · cases move
    · cases ok
    · exact .inr ⟨rfl, next_sound sat good ok⟩
  · exact .inl eq

def supports (p : Program) (j : JudgedW) (c : Cube) : Branch Nat → Sv → Sx Bool
  | .atom i, s => isValue j i true c s
  | .and f g, s => (supports p j c f s).bind fun b => if b then supports p j c g s else .ok false
  | .or f g, s => (supports p j c f s).bind fun b => if b then .ok true else supports p j c g s
  | .implies f g, s => match f with
    | .atom i => (isValue j i true c s).bind fun b => if b then supports p j c g s else .ok true
    | _ => .ok false
  | .possiblyNext f, s => next p c s (supports p j c f)
  | .possibly f, s => near p c s true (supports p j c f)
  | .possiblyWithin k f, s => near p c s (decide (0 < k)) (supports p j c f)
  | _, _ => .ok false

theorem atom_sound {j i c s ρ b} (sat : Cube.Sat c ρ) (ok : isValue j i true c s = .ok b) :
    j.Says i (s.inst ρ) ↔ b = true := by
  obtain ⟨a, value, iff⟩ := isValue_sound sat ok
  simp only [JudgedW.Says, value, SourceSem.Res.ok.injEq, iff]

theorem supports_sound {p : Program} {j c ρ} (sat : Cube.Sat c ρ) (safe : p.Safe)
    (form : Branch Nat) {s : Sv} (r : Reached p (s.inst ρ))
    (ok : supports p j c form s = .ok true) : form.At p j.Says (s.inst ρ) := by
  induction form generalizing s with
  | atom i => exact (atom_sound sat ok).mpr rfl
  | and f g ih ig =>
    simp only [supports, Sx.bind] at ok
    split at ok <;> try contradiction
    rename_i b eq
    cases b
    · cases ok
    · exact ⟨ih r eq, ig r ok⟩
  | or f g ih ig =>
    simp only [supports, Sx.bind] at ok
    split at ok <;> try contradiction
    rename_i b eq
    cases b
    · exact Or.inr (ig r ok)
    · exact Or.inl (ih r eq)
  | implies f g _ ig =>
    simp only [supports, Sx.bind] at ok
    split at ok
    · split at ok <;> try contradiction
      rename_i b eq
      intro antecedent
      rw [ite_eq_left ((atom_sound sat eq).mp antecedent)] at ok
      exact ig r ok
    · cases ok
  | possiblyNext f ih =>
    obtain ⟨t, m, ne, yes⟩ := next_sound sat (safe _ r) ok
    exact ⟨_, m, ne, ih (.step r m) yes⟩
  | possibly f ih =>
    apply Branch.possibly_iff.mpr
    rcases near_sound sat (safe _ r) ok with now | ⟨_, t, m, _, yes⟩
    · exact ⟨_, .here _, ih r now⟩
    · exact ⟨_, .step m (.here _), ih (.step r m) yes⟩
  | possiblyWithin k f ih =>
    rcases near_sound sat (safe _ r) ok with now | ⟨can, t, m, _, yes⟩
    · obtain ⟨σ, go⟩ := p.onward (s.inst ρ)
      exact ⟨σ, go, 0, Nat.zero_le _, go.from_.symm ▸ ih r now⟩
    · obtain ⟨σ, go⟩ := p.onward (t.inst ρ)
      have pos := of_decide_eq_true can
      refine ⟨_, go.cons m, 1, ?_, ?_⟩
      · simp only [changed]
        split <;> omega
      · change f.At p j.Says (σ 0)
        rw [go.from_]
        exact ih (.step r m) yes
  | _ => simp [supports] at ok

end F0.V11.LocalChoices
