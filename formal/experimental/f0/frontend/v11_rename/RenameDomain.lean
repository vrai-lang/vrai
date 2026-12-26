import RenameExpr

/-!
# Loops over reordered sets

A successful quantifier either read every element or has a decisive
witness. Opposite successful results would have read the witness on
both sides. This lemma is about V11Core, not about absence of faults
in a Rust evaluator which visits additional elements.
-/

namespace F0.V11.Rename
open SourceSem (Res)

structure MatchList {α β} (r : α → β → Prop) (xs : List α) (ys : List β) : Prop where
  left : ∀ x ∈ xs, ∃ y ∈ ys, r x y
  right : ∀ y ∈ ys, ∃ x ∈ xs, r x y

def Domain (n : Nat) (p : Prog) (Γ : List Shape) (d : Core) (s : Shape) : Prop :=
  ∀ (fuel : Nat) {σ xs ys}, Permutation n σ → Args n σ Γ xs ys →
    Both (MatchList (Pair n σ s)) (elements (eval p fuel xs d)) (elements (eval p fuel ys d))

variable {n : Nat} {p : Prog} {Γ : List Shape} {s : Shape} {d b : Core}

theorem elements_ok {a xs} (e : elements a = .ok xs) : a = .ok (.list xs) := by
  unfold elements at e
  split at e <;> try contradiction
  cases e; rfl

theorem plainDomain (a : Expr n p Γ d .plain) : Domain n p Γ d .plain := by
  intro k σ _ _ i h xs ys l r
  cases (a k i h (elements_ok l) (elements_ok r)).eq
  exact ⟨fun x m => ⟨x, m, plain _⟩, fun x m => ⟨x, m, plain _⟩⟩

theorem setDomain (a : Expr n p Γ d (.set s)) : Domain n p Γ d s := by
  intro k σ _ _ i h xs ys l r
  obtain ⟨fits, e⟩ := a k i h (elements_ok l) (elements_ok r)
  obtain ⟨_, eq, _, f⟩ := fits_set.mp fits
  cases eq
  rw [Shape.ren] at e
  cases e
  refine ⟨fun x m => ⟨_, mem_toSet.mpr (List.mem_map_of_mem m), f x m, rfl⟩, fun y m => ?_⟩
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp (mem_toSet.mp m)
  exact ⟨x, mx, f x mx, rfl⟩

theorem quant_cases {a : Bool} {f xs v} (h : quant a f xs = .ok v) :
    (v = .bool a ∧ ∀ x ∈ xs, f x = .ok (.bool a)) ∨
    (v = .bool (!a) ∧ ∃ x ∈ xs, f x = .ok (.bool (!a))) := by
  induction xs with
  | nil => cases h; exact .inl ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [quant] at h
    split at h <;> try contradiction
    rename_i b e
    by_cases same : b = a
    · subst b
      have tail : quant a f xs = .ok v := by cases a <;> exact h
      rcases ih tail with ⟨rfl, all⟩ | ⟨rfl, y, m, ey⟩
      · exact .inl ⟨rfl, List.forall_mem_cons.mpr ⟨e, all⟩⟩
      · exact .inr ⟨rfl, y, List.mem_cons_of_mem _ m, ey⟩
    · have diff : b = !a := by cases a <;> cases b <;> simp_all
      subst b
      exact .inr ⟨by cases a <;> cases h <;> rfl, x, List.mem_cons_self, e⟩

theorem quant_pair {a σ xs ys f g}
    (m : MatchList (Pair n σ s) xs ys)
    (body : ∀ x y, Pair n σ s x y → Both (Pair n σ .plain) (f x) (g y)) :
    Both (Pair n σ .plain) (quant a f xs) (quant a g ys) := by
  intro _ _ l r
  rcases quant_cases l with ⟨rfl, all⟩ | ⟨rfl, x, mx, ex⟩ <;>
    rcases quant_cases r with ⟨rfl, every⟩ | ⟨rfl, y, my, ey⟩
  · exact plain _
  · obtain ⟨u, mu, p⟩ := m.right y my
    exact (body u y p (all u mu) ey)
  · obtain ⟨v, mv, p⟩ := m.left x mx
    exact (body x v p ex (every v mv))
  · exact plain _

theorem quantifier (domain : Domain n p Γ d s) (body : Expr n p (s :: Γ) b .plain) :
    Expr n p Γ (.all d b) .plain ∧ Expr n p Γ (.exists_ d b) .plain := by
  constructor <;> rintro (_ | k) σ xs ys i h
  · intro _ _ l; cases l
  · exact Both.bind (f := quant true fun x => eval p k (x :: xs) b)
      (g := quant true fun y => eval p k (y :: ys) b)
      (domain k i h) fun _ _ m => quant_pair m fun _ _ a => body k i (.cons a h)
  · intro _ _ l; cases l
  · exact Both.bind (f := quant false fun x => eval p k (x :: xs) b)
      (g := quant false fun y => eval p k (y :: ys) b)
      (domain k i h) fun _ _ m => quant_pair m fun _ _ a => body k i (.cons a h)

end F0.V11.Rename
