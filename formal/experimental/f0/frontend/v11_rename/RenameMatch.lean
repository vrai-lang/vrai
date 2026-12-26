import RenameExpr

/-!
# Constructor patterns in expressions

An arm must be skipped on both sides, or be taken on both sides with
related fields bound in the actual order of the locals. These rules
cover unguarded constructor arms whose fields are all binders.
-/

namespace F0.V11.Rename

variable {n : Nat} {σ : List Nat} {p : Prog} {s t : Shape} {Γ ss : List Shape}
  {ps : List Pat} {j : Nat}

def Binds (n : Nat) (σ : List Nat) (Γ : List Shape) (a b : Option (List V)) : Prop :=
  (a = none ∧ b = none) ∨ ∃ xs ys, a = some xs ∧ b = some ys ∧ Args n σ Γ xs ys

def binders (ps : List Pat) : Bool :=
  ps.all fun p => match p with | .bind => true | _ => false

theorem fieldBinds {xs ys vs ws} (k : Nat) (all : binders ps = true)
    (a : Args n σ ss xs ys) (h : Args n σ Γ vs ws) :
    (fields (matches_ (k+1)) ps xs vs = none ∧ fields (matches_ (k+1)) ps ys ws = none) ∨
    (ps.length = ss.length ∧ fields (matches_ (k+1)) ps xs vs = some (frame xs vs) ∧
      fields (matches_ (k+1)) ps ys ws = some (frame ys ws)) := by
  induction a generalizing ps vs ws Γ with
  | nil => cases ps <;> simp [fields, frame]
  | cons pair args ih =>
    cases ps with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons p ps =>
      rw [binders, List.all_cons, Bool.and_eq_true] at all
      obtain ⟨bind, rest⟩ := all
      cases p <;> try contradiction
      rcases ih rest (.cons pair h) with skip | ⟨len, l, r⟩
      · exact .inl skip
      · exact .inr ⟨congrArg Nat.succ len, l, r⟩

def Pattern (n : Nat) (s : Shape) (pat : Pat) (ss : List Shape) : Prop :=
  ∀ (k : Nat) {σ x y Γ xs ys}, Pair n σ s x y → Args n σ Γ xs ys →
    Binds n σ (ss.reverse ++ Γ) (matches_ (k+2) pat x xs) (matches_ (k+2) pat y ys)

theorem sameFields (vs : List V) : Args n σ (List.replicate vs.length .plain) vs vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (plain v) ih

theorem plainPattern (all : binders ps = true) :
    Pattern n .plain (.con j ps) (List.replicate ps.length .plain) := by
  intro k σ x y Γ xs ys pair h
  cases pair.eq
  cases x with
  | con i vs =>
    by_cases e : Nat.beq j i = true
    · simp only [matches_, e, ite_true]
      have a := sameFields (n := n) (σ := σ) vs
      rcases fieldBinds k all a h with skip | ⟨len, l, r⟩
      · exact .inl skip
      · rw [List.length_replicate] at len
        rw [len]
        exact .inr ⟨_, _, l, r, a.frame h⟩
    · simp only [matches_, e]
      exact .inl ⟨rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl⟩

theorem rowArgs {rows vs} (e : nth rows j = some ss) (f : fitsRow n rows j vs = true) :
    Args n σ ss vs (renRow (act σ) rows j vs) := by
  induction rows generalizing j with
  | nil => cases j <;> cases e
  | cons row rows ih =>
    cases j with
    | zero => cases e; exact ofRow f
    | succ j => exact ih (j := j) e f

theorem rowPattern {rows} (e : nth rows j = some ss) (all : binders ps = true) :
    Pattern n (.con rows) (.con j ps) ss := by
  rintro k σ x _ Γ xs ys ⟨fit, rfl⟩ h
  obtain ⟨i, vs, rfl, f⟩ := fits_con.mp fit
  by_cases eq : Nat.beq j i = true
  · have atRow : nth rows i = some ss := Nat.eq_of_beq_eq_true eq ▸ e
    have a := rowArgs (σ := σ) atRow f
    simp only [matches_, Shape.ren, eq, ite_true]
    rcases fieldBinds k all a h with skip | ⟨_, l, r⟩
    · exact .inl skip
    · exact .inr ⟨_, _, l, r, a.frame h⟩
  · simp only [matches_, Shape.ren, eq]
    exact .inl ⟨rfl, rfl⟩

abbrev Cases := List (Pat × Option Core × Core)

def caseValue (ev : Eval) (x : V) (env : List V) (arms : Cases) :=
  (select ev x env arms).bind fun
    | some (env', b) => ev env' b
    | none => bad "match"

def Branches (n : Nat) (p : Prog) (Γ : List Shape) (s : Shape) (arms : Cases) (t : Shape) : Prop :=
  ∀ (fuel : Nat) {σ x y xs ys}, Permutation n σ → Pair n σ s x y → Args n σ Γ xs ys →
    Both (Pair n σ t) (caseValue (eval p fuel) x xs arms) (caseValue (eval p fuel) y ys arms)

theorem noBranches : Branches n p Γ s [] t := by
  intro _ _ _ _ _ _ _ _ _ _ _ l
  cases l

theorem addBranch {pat b rest} (a : Pattern n s pat ss) (z : Expr n p (ss.reverse ++ Γ) b t)
    (tail : Branches n p Γ s rest t) : Branches n p Γ s ((pat, none, b) :: rest) t := by
  intro k σ x y xs ys i pair h
  unfold caseValue
  rw [select, select]
  rw [show patDepth = (patDepth - 2) + 2 from rfl]
  rcases a (patDepth - 2) pair h with ⟨l, r⟩ | ⟨_, _, l, r, bound⟩
  · rw [l, r]
    exact tail k i pair h
  · rw [l, r]
    exact z k i bound

theorem matchExpr {a arms} (arg : Expr n p Γ a s) (body : Branches n p Γ s arms t) :
    Expr n p Γ (.match_ a arms) t := by
  rintro (_ | k) σ xs ys i h
  · intro _ _ l; cases l
  · exact Both.bind (f := fun x => caseValue (eval p k) x xs arms)
      (g := fun y => caseValue (eval p k) y ys arms) (arg k i h) fun _ _ pair => body k i pair h

end F0.V11.Rename
