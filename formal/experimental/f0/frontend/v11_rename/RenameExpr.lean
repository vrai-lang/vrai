import RenameValue

/-!
# Rules for expressions

A pair of environments is arbitrary. The laws quantify over the fuel too, so
a call in a certified expression uses exactly the callee's actual fuel.
-/

namespace F0.V11.Rename
open SourceSem (Res)

def Both {α β} (r : α → β → Prop) (x : Res α) (y : Res β) : Prop :=
  ∀ {a b}, x = .ok a → y = .ok b → r a b

theorem success {α β} {v : Res α} {f : α → Res β} {x}
    (e : v.bind f = .ok x) : ∃ a, v = .ok a ∧ f a = .ok x := by
  cases v with
  | ok a => exact ⟨a, rfl, e⟩
  | _ => contradiction

theorem Both.bind {α β δ γ} {r : α → β → Prop} {q : δ → γ → Prop} {x y}
    {f : α → Res δ} {g : β → Res γ} (a : Both r x y)
    (b : ∀ u v, r u v → Both q (f u) (g v)) : Both q (x.bind f) (y.bind g) := by
  intro _ _ l h
  obtain ⟨u, lu, l⟩ := success l
  obtain ⟨v, hv, h⟩ := success h
  exact b u v (a lu hv) l h

def Expr (n : Nat) (p : Prog) (Γ : List Shape) (e : Core) (s : Shape) : Prop :=
  ∀ (fuel : Nat) {σ xs ys}, Permutation n σ → Args n σ Γ xs ys →
    Both (Pair n σ s) (eval p fuel xs e) (eval p fuel ys e)

def Terms (n : Nat) (p : Prog) (Γ : List Shape) (es : List Core) (ss : List Shape) : Prop :=
  ∀ (fuel : Nat) {σ xs ys}, Permutation n σ → Args n σ Γ xs ys →
    Both (Args n σ ss) (evals (eval p fuel xs) es) (evals (eval p fuel ys) es)

variable {n : Nat} {p : Prog} {Γ ss : List Shape} {s t : Shape} {a b c : Core}
  {es : List Core} {j : Nat}

theorem literalPlain {x} : Expr n p Γ (.lit x) .plain := by
  rintro (_ | k) σ _ _ _ _ _ _ l r
  · cases l
  · cases l; cases r; exact plain _

theorem literal {x} (e : fixed n s x = true) : Expr n p Γ (.lit x) s := by
  rintro (_ | k) σ _ _ i _ _ _ l r
  · cases l
  · cases l; cases r; exact Pair.fixed e i

theorem localVar (e : nth Γ j = some s) : Expr n p Γ (.var j) s := by
  rintro (_ | k) σ xs ys _ h _ _ l r
  · cases l
  · change evLocal xs j = _ at l
    change evLocal ys j = _ at r
    unfold evLocal at l r
    split at l <;> try contradiction
    split at r <;> try contradiction
    cases l; cases r
    exact h.atIndex e (by assumption) (by assumption)

theorem noArgs : Terms n p Γ [] [] := by
  intro _ _ _ _ _ _ _ _ l r
  cases l; cases r; exact .nil

theorem evals_cons {ev : Core → Res V} {vs} (h : evals ev (a :: es) = .ok vs) :
    ∃ v ws, ev a = .ok v ∧ evals ev es = .ok ws ∧ vs = v :: ws := by
  unfold evals at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨_, _, by assumption, by assumption, rfl⟩

theorem moreArgs (x : Expr n p Γ a s) (xs : Terms n p Γ es ss) : Terms n p Γ (a :: es) (s :: ss) := by
  intro k σ _ _ i h _ _ l r
  obtain ⟨_, _, lh, ls, rfl⟩ := evals_cons l
  obtain ⟨_, _, rh, rs, rfl⟩ := evals_cons r
  exact .cons (x k i h lh rh) (xs k i h ls rs)

theorem op {o} (args : Terms n p Γ es ss) (rule : Operator n o ss s) :
    Expr n p Γ (.op o es) s := by
  rintro (_ | k) σ _ _ i h
  · intro _ _ l; cases l
  · exact Both.bind (f := apply o) (g := apply o) (args k i h) fun _ _ a => fun {_ _} l r => rule i a l r

theorem record {rows} (args : Terms n p Γ es ss) (e : nth rows j = some ss) :
    Expr n p Γ (.con j es) (.con rows) := by
  rintro (_ | k) σ _ _ i h
  · intro _ _ l; cases l
  · refine Both.bind (f := fun vs => .ok (V.con j vs)) (g := fun vs => .ok (V.con j vs))
      (args k i h) ?_
    intro xs ys a _ _ l r
    cases l; cases r
    obtain ⟨f, rfl⟩ := a.row
    have row : fitsRow n rows j xs = true ∧
        renRow (act σ) rows j xs = renArgs (act σ) ss xs := by
      clear args h
      induction rows generalizing j with
      | nil => cases j <;> cases e
      | cons row rows ih =>
        cases j with
        | zero => cases e; exact ⟨f, rfl⟩
        | succ j => exact ih (j := j) e
    exact ⟨row.1, congrArg (V.con j) row.2.symm⟩

theorem ordinaryRecord (args : Terms n p Γ es ss) (e : ss.all Shape.isPlain = true) :
    Expr n p Γ (.con j es) .plain := by
  rintro (_ | k) σ _ _ i h
  · intro _ _ l; cases l
  · refine Both.bind (f := fun vs => .ok (V.con j vs)) (g := fun vs => .ok (V.con j vs))
      (args k i h) ?_
    intro xs ys a _ _ l r
    cases l; cases r
    rw [a.eq e]
    exact plain _

theorem ordinaryList (args : Terms n p Γ es ss) (e : ss.all Shape.isPlain = true) :
    Expr n p Γ (.list es) .plain := by
  rintro (_ | k) σ _ _ i h
  · intro _ _ l; cases l
  · refine Both.bind (f := fun vs => .ok (V.list vs)) (g := fun vs => .ok (V.list vs))
      (args k i h) ?_
    intro xs ys a _ _ l r
    cases l; cases r
    rw [a.eq e]
    exact plain _

theorem sequence (args : Terms n p Γ es ss) (e : ss.all (Shape.same s) = true) :
    Expr n p Γ (.list es) (.seq s) := by
  rintro (_ | k) σ _ _ i h
  · intro _ _ l; cases l
  · refine Both.bind (f := fun vs => .ok (V.list vs)) (g := fun vs => .ok (V.list vs))
      (args k i h) ?_
    intro xs ys a _ _ l r
    cases l; cases r
    obtain ⟨f, rfl⟩ := a.uniform e
    exact ⟨fits_seq.mpr ⟨_, rfl, f⟩, rfl⟩

theorem store {ty} (x : Expr n p Γ a s) : Expr n p Γ (.store ty a) s := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · change evStore p (interp p k).ev xs ty a = _ at l
    change evStore p (interp p k).ev ys ty a = _ at r
    unfold evStore at l r
    obtain ⟨_, la, l⟩ := success l
    obtain ⟨_, ra, r⟩ := success r
    obtain ⟨_, _, l⟩ := success l
    obtain ⟨_, _, r⟩ := success r
    cases l; cases r
    exact x k i h la ra

theorem letExpr (x : Expr n p Γ a s) (y : Expr n p (s :: Γ) b t) :
    Expr n p Γ (.let_ a b) t := by
  rintro (_ | k) σ xs ys i h
  · intro _ _ l; cases l
  · exact Both.bind (f := fun v => eval p k (v :: xs) b) (g := fun v => eval p k (v :: ys) b)
      (x k i h) fun _ _ e => y k i (.cons e h)

theorem branch {α} {v : Res V} {yes no : Unit → Res α} {x}
    (h : onBool v yes no .fault .gap = .ok x) :
    ∃ b, v = .ok (.bool b) ∧ (if b then yes () else no ()) = .ok x := by
  unfold onBool at h
  split at h <;> first | exact ⟨true, rfl, h⟩ | exact ⟨false, rfl, h⟩ | contradiction

theorem cond (x : Expr n p Γ c .plain) (y : Expr n p Γ a s) (z : Expr n p Γ b s) :
    Expr n p Γ (.ite c a b) s := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · change evalStep p (interp p k) xs (.ite c a b) = _ at l
    change evalStep p (interp p k) ys (.ite c a b) = _ at r
    rw [evalStep] at l r
    obtain ⟨u, lu, l⟩ := branch l
    obtain ⟨v, rv, r⟩ := branch r
    cases (x k i h lu rv).eq
    cases u
    · exact z k i h l r
    · exact y k i h l r

theorem Args.frame {σ xs ys vs ws ts} (e : Args n σ ss xs ys) (h : Args n σ ts vs ws) :
    Args n σ (ss.reverse ++ ts) (F0.V11.frame xs vs) (F0.V11.frame ys ws) := by
  induction e generalizing vs ws ts with
  | nil => exact h
  | cons a _ ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (.cons a h)

theorem call (args : Terms n p Γ es ss) (e : nth p.funcs j = some b)
    (body : Expr n p ss.reverse b s) : Expr n p Γ (.call j es) s := by
  rintro (_ | k) σ xs ys i h _ _ l r
  · cases l
  · change evCall p (interp p k).ev xs j es = _ at l
    change evCall p (interp p k).ev ys j es = _ at r
    unfold evCall at l r
    obtain ⟨_, la, l⟩ := success l
    obtain ⟨_, ra, r⟩ := success r
    rw [e] at l r
    have a := (args k i h la ra).frame .nil
    rw [List.append_nil] at a
    exact body k i a l r

end F0.V11.Rename
