import RenameSource

/-!
# Symmetry at a state constraint

Use safety within the constraints to get successful evaluations on
both sides of every boundary, including rejected raw successors. No
transition or safety assumption is made about a rejected state.
-/

namespace F0.V11.Rename
open SourceSem (Res)

variable {n : Nat} {σ : List Nat} {s : Shape} {q : Program} {c : Context}
  {x y : V} {ks : List Constraint}

def Predicates (q : Program) (n : Nat) (s : Shape) (ks : List Constraint) : Prop :=
  ∀ k ∈ ks, ∃ b, nth q.prog.funcs k.pred = some b ∧ Expr n q.prog [s] b .plain

theorem holds_ok {j v answer} (h : q.holds j [v] = .ok answer) :
    eval q.prog budget [] (.call j [.lit v]) = .ok (.bool answer) := by
  unfold Program.holds at h
  simp only [List.map_cons, List.map_nil] at h
  split at h <;> try contradiction
  cases h; assumption

theorem admitsEqual (all : Predicates q n s ks) (i : Permutation n σ) (p : Pair n σ s x y) :
    Both Eq (q.admits ks x) (q.admits ks y) := by
  unfold Program.admits
  induction ks with
  | nil => intro _ _ a b; cases a; cases b; rfl
  | cons k ks ih =>
    obtain ⟨⟨body, e, law⟩, tail⟩ := List.forall_mem_cons.mp all
    have head : Both Eq (q.holds k.pred [x]) (q.holds k.pred [y]) := by
      intro _ _ a b
      have l := holds_ok a
      have r := holds_ok b
      rw [call_eval, e] at l r
      exact V.bool.inj (law inner i (.cons p .nil) l r).eq
    intro a b l r
    rw [Program.meets] at l r
    cases h : q.holds k.pred [x] with
    | ok u =>
      rw [h] at l
      cases j : q.holds k.pred [y] with
      | ok v =>
        rw [j] at r
        cases head h j
        cases u
        · cases l; cases r; rfl
        · exact ih tail l r
      | _ => rw [j] at r; cases r
    | _ => rw [h] at l; cases l

theorem noSteps (steps : c.steps = []) (prev : Option V) (w : V) :
    c.lets prev w = c.base.admits c.filters w := by
  unfold Context.lets
  cases c.base.admits c.filters w with
  | ok b => cases b <;> cases prev <;> simp [steps, Program.meets]
  | _ => rfl

theorem admission {a b} (steps : c.steps = []) (all : Predicates c.base n s c.filters)
    (i : Permutation n σ) (p : Pair n σ s x y) (l : c.Boundary a x) (r : c.Boundary b y) :
    c.lets a x = c.lets b y := by
  have ok : ∀ u w, c.Boundary u w → ∃ t, c.lets u w = .ok t := by
    rintro u w (h | ⟨h, _⟩)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨_, le⟩ := ok _ _ l
  obtain ⟨_, re⟩ := ok _ _ r
  rw [le, re]
  rw [noSteps steps] at le re
  exact congrArg Res.ok (admitsEqual all i p le re)

/-- Pair every raw successor. The last conjunct records whether the
state constraint lets the respective search go on to this successor. -/
structure FilterLaw (c : Context) (n : Nat) (s : Shape) : Prop where
  starts : ∀ σ, σ.Perm (List.range n) → ∀ v ∈ c.base.starts,
    s.ren (act σ) v ∈ c.base.starts ∧ c.lets none v = c.lets none (s.ren (act σ) v)
  within : ∀ σ, σ.Perm (List.range n) → ∀ v, c.Within v →
    s.fits n v = true ∧ c.Within (s.ren (act σ) v)
  next : ∀ σ, σ.Perm (List.range n) → ∀ v, c.Within v →
    MatchList (fun x y => Pair n σ s x y ∧
      c.lets (some v) x = c.lets (some (s.ren (act σ) v)) y)
      (c.base.edges v) (c.base.edges (s.ren (act σ) v))
  failure : ∀ σ, σ.Perm (List.range n) → ∀ v, c.Within v →
    c.base.diagnostic (s.ren (act σ) v) = c.base.diagnostic v

theorem filteredSymmetry (safe : c.Filtered) (steps : c.steps = [])
    (rule : Rule c.base n s) (all : Predicates c.base n s c.filters) : FilterLaw c n s := by
  obtain ⟨_, initial, boundary⟩ := safe
  have start : ∀ σ, σ.Perm (List.range n) → ∀ v ∈ c.base.starts,
      s.ren (act σ) v ∈ c.base.starts ∧ c.lets none v = c.lets none (s.ren (act σ) v) := by
    intro σ h v m
    obtain ⟨fits, move⟩ := closedStarts_ren rule.1 m
    exact ⟨move σ h, admission steps all (in_group h) ⟨fits, rfl⟩
      (initial v m) (initial _ (move σ h))⟩
  have paired : ∀ σ, σ.Perm (List.range n) → ∀ u v, c.Within u → c.Within v → Pair n σ s u v →
      MatchList (fun x y => Pair n σ s x y ∧ c.lets (some u) x = c.lets (some v) y)
        (c.base.edges u) (c.base.edges v) := by
    intro σ h u v ru rv pair
    obtain ⟨a, left⟩ := boundary u ru
    obtain ⟨b, right⟩ := boundary v rv
    have m := cleanSteps rule (in_group h) pair a b
    constructor
    · intro x mx
      obtain ⟨y, my, p⟩ := m.left x mx
      exact ⟨y, my, p, admission steps all (in_group h) p (left x mx) (right y my)⟩
    · intro y my
      obtain ⟨x, mx, p⟩ := m.right y my
      exact ⟨x, mx, p, admission steps all (in_group h) p (left x mx) (right y my)⟩
  have within : ∀ σ, σ.Perm (List.range n) → ∀ v, c.Within v →
      s.fits n v = true ∧ c.Within (s.ren (act σ) v) := by
    intro σ h v r
    induction r with
    | start m yes =>
      obtain ⟨mem, eq⟩ := start σ h _ m
      exact ⟨(closedStarts_ren rule.1 m).1, .start mem (eq.symm.trans yes)⟩
    | step r m yes ih =>
      obtain ⟨_, mem, ⟨fit, rfl⟩, eq⟩ := (paired σ h _ _ r ih.2 ⟨ih.1, rfl⟩).left _ m
      exact ⟨fit, .step ih.2 mem (eq.symm.trans yes)⟩
  exact ⟨start, within, fun σ h v r => paired σ h _ _ r (within σ h v r).2
    ⟨(within σ h v r).1, rfl⟩, fun σ h v r =>
      (boundary _ (within σ h v r).2).1.trans (boundary v r).1.symm⟩

end F0.V11.Rename
