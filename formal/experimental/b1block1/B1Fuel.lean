import B1Equiv
import FeasRows

namespace B1.Fuel
open B1Feas Pipeline Pipeline.Lowering TypedTLA

-- Exactly the recursive positions of the symmetric normalizer. Scalar
-- subterms use structural recursion independent of this parameter.
-- Traverse the list structurally too, so closed comparisons reduce in
-- the kernel without unfolding a well-founded fixpoint.
mutual
  def height : Action → Nat
    | .any xs => heights xs + 1
    | .req _ a | .letAct _ _ a => height a + 1
    | _ => 1
  def heights : List Action → Nat
    | [] => 0
    | a :: xs => max (height a) (heights xs)
end

theorem child {a : Action} {xs : List Action} (h : a ∈ xs) :
    height a ≤ heights xs := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rw [heights]
    rcases List.mem_cons.mp h with rfl | ha
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ha) (Nat.le_max_right _ _)

theorem saturated {n : Nat} {a : Action} (enough : height a ≤ n) (k : Nat) (D : List Var) :
    action (k+n) D a = action n D a := by
  induction n generalizing a D with
  | zero => cases a <;> simp [height] at enough
  | succ n ih =>
    cases a with
    | any xs =>
      simp only [height,Nat.succ_le_succ_iff] at enough
      simp only [action]
      congr 1
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro b hb
      exact congrArg arms (ih (Nat.le_trans (child hb) enough) D)
    | letAct x e a | req e a =>
      simp only [height,Nat.succ_le_succ_iff] at enough
      simp only [action]
      congr 1
      exact ih enough _
    | _ => simp [action]

def depth (m : Model) := max (height m.init) (height m.next)

theorem norm_fixed {m n} (h : depth m ≤ n) (k : Nat) :
    norm (k+n) m = norm n m := by
  obtain ⟨i,j⟩ := Nat.max_le.mp h
  simp only [norm,saturated i,saturated j]

def budget (ir : SpockIR.Ctx) (e : Model) : Nat :=
  match (mkCx ir).bind (fun c => liftModel c liftFuel) with
  | some l => max (depth l) (depth e)
  | none => 0

theorem fixed (ir : SpockIR.Ctx) (e : Model) (k : Nat) :
    compareIR ir e (k + budget ir e) = compareIR ir e (budget ir e) := by
  unfold compareIR budget
  cases mkCx ir with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases liftModel c liftFuel with
    | none => rfl
    | some l =>
      simp only [norm_fixed (Nat.le_max_left (depth l) (depth e)),
        norm_fixed (Nat.le_max_right (depth l) (depth e))]

def profile : Rows.Profile where
  test ir e := compareIR ir e (budget ir e)
  transfer h := (comparison h).2.2

theorem compared {ir m} (ok : profile.test ir m = true) :
    Rows.Compared profile ir m ∧
    ∃ c l, mkCx ir = some c ∧ liftModel c liftFuel = some l ∧ ModelEquiv l m := by
  obtain ⟨order,⟨c,l,cx,lift,agree,_⟩,_⟩ := comparison ok
  exact ⟨⟨order,ok⟩,c,l,cx,lift,agree⟩

end B1.Fuel
