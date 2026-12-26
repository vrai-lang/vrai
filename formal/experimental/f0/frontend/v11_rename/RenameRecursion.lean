import RenameCollect

/-!
# Direct recursion by induction on evaluator fuel

The regular expression rules assume a proof for the body of each call.
For a direct self-call, assume that proof only at strictly smaller fuel.
The assumption is local to a checked body, argument shapes and result shape.
Nothing here asserts that the function terminates.
-/

namespace F0.V11.Rename

structure Signature where
  args : List Shape
  body : Core
  result : Shape

def Earlier (n : Nat) (p : Prog) (r : Signature) (k : Nat) : Prop :=
  ∀ j, j < k → ∀ {σ xs ys}, Permutation n σ → Args n σ r.args.reverse xs ys →
    Both (Pair n σ r.result) (eval p j xs r.body) (eval p j ys r.body)

def Under (n : Nat) (p : Prog) (r : Signature) (Γ : List Shape) (e : Core) (s : Shape) : Prop :=
  ∀ k, Earlier n p r k → ∀ j, j ≤ k → ∀ {σ xs ys}, Permutation n σ → Args n σ Γ xs ys →
    Both (Pair n σ s) (eval p j xs e) (eval p j ys e)

def Iter (n : Nat) (p : Prog) (r : Signature) (Γ : List Shape) (e : Core) (s : Shape) : Prop :=
  ∀ k, Earlier n p r k → ∀ j, j ≤ k → ∀ {σ xs ys}, Permutation n σ → Args n σ Γ xs ys →
    Both (MatchList (Pair n σ s)) (elements (eval p j xs e)) (elements (eval p j ys e))

variable {n : Nat} {p : Prog} {r : Signature} {Γ : List Shape} {a b c d : Core} {s t : Shape}

theorem fixedExpr (h : Expr n p Γ a s) : Under n p r Γ a s := fun _ _ j _ => h j
theorem fixedDomain (h : Domain n p Γ d s) : Iter n p r Γ d s := fun _ _ j _ => h j

theorem recursive (step : Under n p r r.args.reverse r.body r.result) :
    Expr n p r.args.reverse r.body r.result := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih => exact step k ih k (Nat.le_refl k)

theorem recur {j es} (args : Terms n p Γ es r.args) (e : nth p.funcs j = some r.body) :
    Under n p r Γ (.call j es) r.result := by
  rintro fuel ih (_ | k) lt σ xs ys i h _ _ l u
  · cases l
  · change evCall p (interp p k).ev xs j es = _ at l
    change evCall p (interp p k).ev ys j es = _ at u
    unfold evCall at l u
    obtain ⟨_, la, l⟩ := success l
    obtain ⟨_, ra, u⟩ := success u
    rw [e] at l u
    have a := (args k i h la ra).frame .nil
    rw [List.append_nil] at a
    exact ih k lt i a l u

theorem underStore {ty} (x : Under n p r Γ a s) : Under n p r Γ (.store ty a) s := by
  rintro fuel ih (_ | k) lt σ xs ys i h _ _ l u
  · cases l
  · change evStore p (interp p k).ev xs ty a = _ at l
    change evStore p (interp p k).ev ys ty a = _ at u
    unfold evStore at l u
    obtain ⟨_, la, l⟩ := success l
    obtain ⟨_, ra, u⟩ := success u
    obtain ⟨_, _, l⟩ := success l
    obtain ⟨_, _, u⟩ := success u
    cases l; cases u
    exact x fuel ih k (Nat.le_of_lt lt) i h la ra

theorem underCond (x : Expr n p Γ c .plain) (y : Under n p r Γ a s) (z : Under n p r Γ b s) :
    Under n p r Γ (.ite c a b) s := by
  rintro fuel ih (_ | k) lt σ xs ys i h _ _ l u
  · cases l
  · change evalStep p (interp p k) xs (.ite c a b) = _ at l
    change evalStep p (interp p k) ys (.ite c a b) = _ at u
    rw [evalStep] at l u
    obtain ⟨v, lu, l⟩ := branch l
    obtain ⟨_, rv, u⟩ := branch u
    cases (x k i h lu rv).eq
    cases v
    · exact z fuel ih k (Nat.le_of_lt lt) i h l u
    · exact y fuel ih k (Nat.le_of_lt lt) i h l u

theorem iterateSet (a : Under n p r Γ d (.set s)) : Iter n p r Γ d s := by
  intro fuel ih k lt σ _ _ i h xs ys l u
  obtain ⟨fits, e⟩ := a fuel ih k lt i h (elements_ok l) (elements_ok u)
  obtain ⟨_, eq, _, f⟩ := fits_set.mp fits
  cases eq
  rw [Shape.ren] at e
  cases e
  refine ⟨fun x m => ⟨_, mem_toSet.mpr (List.mem_map_of_mem m), f x m, rfl⟩, fun y m => ?_⟩
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp (mem_toSet.mp m)
  exact ⟨x, mx, f x mx, rfl⟩

theorem underCollect (domain : Iter n p r Γ d s) (body : Iter n p r (s :: Γ) b t) :
    Iter n p r Γ (.collect d b) t := by
  rintro fuel ih (_ | k) lt σ xs ys i h _ _ l u
  · cases l
  · have l := elements_ok l
    have u := elements_ok u
    change evCollect (eval p k) xs d b = _ at l
    change evCollect (eval p k) ys d b = _ at u
    unfold evCollect at l u
    obtain ⟨_, a, l⟩ := success l
    obtain ⟨_, e, u⟩ := success u
    obtain ⟨_, lx, l⟩ := success l
    obtain ⟨_, ry, u⟩ := success u
    cases l; cases u
    exact gather_pair (f := fun v => eval p k (v :: xs) b) (g := fun v => eval p k (v :: ys) b)
      (domain fuel ih k (Nat.le_of_lt lt) i h a e)
      (fun _ _ pair => body fuel ih k (Nat.le_of_lt lt) i (.cons pair h)) lx ry

theorem underSet (domain : Iter n p r Γ d s) : Under n p r Γ (.op .toSet [d]) (.set s) := by
  rintro fuel ih (_ | k) lt σ xs ys i h _ _ l u
  · cases l
  · have one : ∀ env, eval p (k+1) env (.op .toSet [d]) =
        (eval p k env d).bind (fun a => apply .toSet [a]) := by
      intro env
      change (evals (eval p k env) [d]).bind _ = _
      rw [evals]
      cases eval p k env d <;> rfl
    rw [one] at l u
    obtain ⟨_, a, rfl⟩ := set_ok l
    obtain ⟨_, e, rfl⟩ := set_ok u
    exact fromDomain (domain fuel ih k (Nat.le_of_lt lt) i h a e)

end F0.V11.Rename
