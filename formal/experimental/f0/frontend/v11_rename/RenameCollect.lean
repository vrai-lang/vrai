import RenameDomain

/-!
# Unordered comprehensions

`collect` concatenates the lists produced by the iterations. Even when
corresponding iterations give the same elements, the concatenations may
have different orders. Only the enclosing conversion to a set can consume
this relation as an expression rule.
-/

namespace F0.V11.Rename
open SourceSem (Res)

variable {n : Nat} {p : Prog} {Γ : List Shape} {s t : Shape} {d b c : Core}

theorem seqDomain (a : Expr n p Γ d (.seq s)) : Domain n p Γ d s := by
  intro k σ _ _ i h xs ys l r
  obtain ⟨fits, e⟩ := a k i h (elements_ok l) (elements_ok r)
  obtain ⟨_, eq, f⟩ := fits_seq.mp fits
  cases eq
  rw [Shape.ren] at e
  cases e
  refine ⟨fun x m => ⟨_, List.mem_map_of_mem m, f x m, rfl⟩, fun y m => ?_⟩
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
  exact ⟨x, mx, f x mx, rfl⟩

theorem filtered (guard : Expr n p Γ c .plain) (a : Domain n p Γ b s) :
    Domain n p Γ (.ite c b (.lit (.list []))) s := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · have l := elements_ok l
    have r := elements_ok r
    change evalStep p (interp p k) xs (.ite c b (.lit (.list []))) = _ at l
    change evalStep p (interp p k) ys (.ite c b (.lit (.list []))) = _ at r
    rw [evalStep] at l r
    obtain ⟨u, lu, l⟩ := branch l
    obtain ⟨v, rv, r⟩ := branch r
    cases (guard k i h lu rv).eq
    cases u
    · cases k <;> cases l
      cases r
      constructor <;> simp
    · exact a k i h (congrArg elements l) (congrArg elements r)

theorem collected {f xs us} (h : gather f xs = .ok us) :
    (∀ x ∈ xs, ∃ ws, f x = .ok (.list ws)) ∧
    ∀ u, u ∈ us ↔ ∃ x ∈ xs, ∃ ws, f x = .ok (.list ws) ∧ u ∈ ws := by
  induction xs generalizing us with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [gather] at h
    split at h <;> try contradiction
    rename_i ws a
    split at h <;> try contradiction
    rename_i vs e
    cases h
    obtain ⟨all, each⟩ := ih e
    refine ⟨List.forall_mem_cons.mpr ⟨⟨_, a⟩, all⟩, fun u => ?_⟩
    rw [List.mem_append, each]
    simp [List.mem_cons, or_and_right, exists_or, a]

theorem gather_pair {σ xs ys f g} (m : MatchList (Pair n σ s) xs ys)
    (body : ∀ x y, Pair n σ s x y →
      Both (MatchList (Pair n σ t)) (elements (f x)) (elements (g y))) :
    Both (MatchList (Pair n σ t)) (gather f xs) (gather g ys) := by
  intro us vs l r
  obtain ⟨all, each⟩ := collected l
  obtain ⟨every, one⟩ := collected r
  constructor
  · intro u hu
    obtain ⟨x, mx, _, a, mu⟩ := (each u).mp hu
    obtain ⟨y, my, p⟩ := m.left x mx
    obtain ⟨_, b⟩ := every y my
    obtain ⟨v, mv, e⟩ := (body x y p (congrArg elements a) (congrArg elements b)).left u mu
    exact ⟨v, (one v).mpr ⟨y, my, _, b, mv⟩, e⟩
  · intro v hv
    obtain ⟨y, my, _, b, mv⟩ := (one v).mp hv
    obtain ⟨x, mx, p⟩ := m.right y my
    obtain ⟨_, a⟩ := all x mx
    obtain ⟨u, mu, e⟩ := (body x y p (congrArg elements a) (congrArg elements b)).right v mv
    exact ⟨u, (each u).mpr ⟨x, mx, _, a, mu⟩, e⟩

theorem collection (domain : Domain n p Γ d s) (body : Domain n p (s :: Γ) b t) :
    Domain n p Γ (.collect d b) t := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · have l := elements_ok l
    have r := elements_ok r
    change evCollect (eval p k) xs d b = _ at l
    change evCollect (eval p k) ys d b = _ at r
    unfold evCollect at l r
    obtain ⟨_, a, l⟩ := success l
    obtain ⟨_, e, r⟩ := success r
    obtain ⟨_, lx, l⟩ := success l
    obtain ⟨_, ry, r⟩ := success r
    cases l; cases r
    exact gather_pair (f := fun v => eval p k (v :: xs) b) (g := fun v => eval p k (v :: ys) b)
      (domain k i h a e) (fun _ _ pair => body k i (.cons pair h)) lx ry

theorem fromDomain {σ xs ys} (m : MatchList (Pair n σ s) xs ys) :
    Pair n σ (.set s) (.list (toSet xs)) (.list (toSet ys)) := by
  refine ⟨fits_set.mpr ⟨_, rfl, toSet_ascending _, fun x mx => ?_⟩, ?_⟩
  · obtain ⟨_, _, h⟩ := m.left x (mem_toSet.mp mx)
    exact h.fits
  · rw [Shape.ren, toSet_map_toSet]
    apply congrArg V.list
    apply toSet_eq_iff.mpr
    intro y
    constructor
    · intro my
      obtain ⟨x, mx, e⟩ := m.right y my
      exact List.mem_map.mpr ⟨_, mx, e.image.symm⟩
    · intro my
      obtain ⟨x, mx, rfl⟩ := List.mem_map.mp my
      obtain ⟨_, m, _, rfl⟩ := m.left x mx
      exact m

theorem set_ok {v : Res V} {x} (h : v.bind (fun a => apply .toSet [a]) = .ok x) :
    ∃ xs, elements v = .ok xs ∧ x = .list (toSet xs) := by
  obtain ⟨a, rfl, e⟩ := success h
  cases a <;> try contradiction
  cases e
  exact ⟨_, rfl, rfl⟩

theorem builtSet (domain : Domain n p Γ d s) : Expr n p Γ (.op .toSet [d]) (.set s) := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · have one : ∀ env, eval p (k+1) env (.op .toSet [d]) =
        (eval p k env d).bind (fun a => apply .toSet [a]) := by
      intro env
      change (evals (eval p k env) [d]).bind _ = _
      rw [evals]
      cases eval p k env d <;> rfl
    rw [one] at l r
    obtain ⟨_, a, rfl⟩ := set_ok l
    obtain ⟨_, e, rfl⟩ := set_ok r
    exact fromDomain (domain k i h a e)

end F0.V11.Rename
