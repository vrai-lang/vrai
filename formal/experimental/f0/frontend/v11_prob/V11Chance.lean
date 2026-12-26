/-!
# Chances over choices

What `almost_surely`, `positively_all` and `positively_exists` mean, for states `α` and any list of choices at each state. A
choice is the list of its outcomes. This file knows no model and no source: `V11Prob` applies it to one.

- A **scheduler** picks one of the choices at each step. It may look at every state so far. Where there is no choice, the
  state stays as it is.
- **Weights** give each outcome of each choice at each state a chance. Every chance is positive, those of a choice sum to one,
  and they stay the same whenever that choice is taken at that state. An outcome that is listed twice has two chances, which
  add up.
- The chance to **miss** `P` through step `n` is a finite sum of products of chances. No measure on infinite runs is
  needed for it.
- `P` is reached **almost surely** if for each `m ≥ 1` some `n` makes the chance to miss it through step `n` less than
  `1 / m`. This limit is taken as the definition. That it is probability one for `P` on infinite runs is textbook, and is
  no theorem here.

The chances are numbers of any ordered field without infinite elements (`Numbers`). The real numbers are one and so are the
rational ones, so a property that holds for all weights also holds for irrational ones, although this file has no real numbers.

This file is a part of the statement. What decides the questions on finite graphs is in `V11ChanceCert`.
-/

namespace F0.V11

attribute [local instance] Lean.Grind.Semiring.natCast

/-- An ordered field in which each number is below some natural one. -/
class Numbers (R : Type) extends Lean.Grind.Field R, LE R, LT R, Std.IsLinearOrder R, Std.LawfulOrderLT R,
    Lean.Grind.OrderedRing R where
  archimedean : ∀ x : R, ∃ n : Nat, x < (n : R)

section Chances
variable {α : Type} {R : Type} [Numbers R]

/-- The mean of `f` over the outcomes with these chances. -/
def mean (f : α → R) : List R → List α → R
  | p :: ps, o :: os => p * f o + mean f ps os
  | _, _ => 0

/-- A chance for each outcome of each choice. `chance v a` is about the choice at place `a` of the state `v`. -/
structure Weights (R : Type) [Numbers R] (C : α → List (List α)) where
  chance : α → Nat → List R
  each : ∀ {v a os}, (C v)[a]? = some os → (chance v a).length = os.length
  positive : ∀ {v a os}, (C v)[a]? = some os → ∀ p ∈ chance v a, 0 < p
  total : ∀ {v a os}, (C v)[a]? = some os → mean (fun _ => 1) (chance v a) os = 1

/-- What picks a choice, from the state now and those before it, last first. -/
structure Scheduler (C : α → List (List α)) where
  pick : α → List α → Nat
  enabled : ∀ v past, C v ≠ [] → pick v past < (C v).length

open Classical in
/-- The chance that `P` is true at none of the states from now through `n` more steps. -/
noncomputable def miss {C : α → List (List α)} (w : Weights R C) (s : Scheduler C) (P : α → Prop) : Nat → α → List α → R
  | 0, v, _ => if P v then 0 else 1
  | n + 1, v, past => if P v then 0 else
    match (C v)[s.pick v past]? with
    | some os => mean (fun o => miss w s P n o (v :: past)) (w.chance v (s.pick v past)) os
    | none => miss w s P n v (v :: past)

/-- A question about reaching a goal. -/
inductive Question where
  /-- Every scheduler reaches it with probability one. -/
  | almostSurely
  /-- Every scheduler reaches it with positive probability. -/
  | positivelyAll
  /-- Some scheduler reaches it with positive probability. -/
  | positivelyExists
  deriving DecidableEq, Repr

/-- Is the answer yes at this state, with these weights? -/
def Question.At {C : α → List (List α)} (w : Weights R C) (P : α → Prop) (v : α) : Question → Prop
  | .almostSurely => ∀ s, ∀ m : Nat, 1 ≤ m → ∃ n, miss w s P n v [] * (m : R) < 1
  | .positivelyAll => ∀ s, ∃ n, miss w s P n v [] < 1
  | .positivelyExists => ∃ s, ∃ n, miss w s P n v [] < 1

end Chances

/-- Yes, whatever the weights are. -/
def Question.Always {α : Type} (C : α → List (List α)) (P : α → Prop) (v : α) (q : Question) : Prop :=
  ∀ (R : Type) [Numbers R] (w : Weights R C), q.At w P v

/-- No, whatever the weights are. This is more than that `Always` is false. -/
def Question.Never {α : Type} (C : α → List (List α)) (P : α → Prop) (v : α) (q : Question) : Prop :=
  ∀ (R : Type) [Numbers R] (w : Weights R C), ¬ q.At w P v

/-! ## There are weights -/

theorem Rat.below_nat (x : Rat) : ∃ n : Nat, x < (n : Rat) := by
  refine ⟨(x.floor + 1).toNat, ?_⟩
  have a : x < ((x.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one x
  have b : ((x.floor + 1 : Int) : Rat) ≤ (((x.floor + 1).toNat : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)
  grind

instance : Numbers Rat where
  archimedean := Rat.below_nat

section
variable {α : Type} {C : α → List (List α)}

theorem mean_same {R : Type} [Numbers R] (p : R) : ∀ os : List α, mean (fun _ => 1) (List.replicate os.length p) os = (os.length : R) * p
  | [] => by simp only [mean, List.length_nil, List.replicate_zero]; rw [Lean.Grind.Semiring.natCast_zero]; grind
  | _ :: os => by
    simp only [List.length_cons, List.replicate_succ, mean, mean_same p os]
    rw [Lean.Grind.Semiring.natCast_succ]
    grind

/-- The same chance for each outcome of a choice. -/
def Weights.uniform (live : ∀ v, ∀ os ∈ C v, os ≠ []) : Weights Rat C where
  chance v a := match (C v)[a]? with
    | some os => List.replicate os.length (1 / (os.length : Rat))
    | none => []
  each at_ := by simp only [at_, List.length_replicate]
  positive {v a os} at_ p hp := by
    simp only [at_] at hp
    have n := List.length_pos_iff.mpr (live v os (List.mem_of_getElem? at_))
    have : (0 : Rat) < (os.length : Rat) := Rat.natCast_pos.mpr n
    rw [List.eq_of_mem_replicate hp, Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr this
  total {v a os} at_ := by
    simp only [at_]
    have n := List.length_pos_iff.mpr (live v os (List.mem_of_getElem? at_))
    have : (0 : Rat) < (os.length : Rat) := Rat.natCast_pos.mpr n
    have e := mean_same (R := Rat) (1 / (os.length : Rat)) os
    refine e.trans ?_
    show (os.length : Rat) * (1 / (os.length : Rat)) = 1
    grind

/-- **No question has both answers.** So neither is empty: there are weights for every graph whose choices have outcomes. -/
theorem Question.apart (live : ∀ v, ∀ os ∈ C v, os ≠ []) {P : α → Prop} {v} {q : Question} (yes : q.Always C P v) :
    ¬ q.Never C P v := fun no => no Rat (.uniform live) (yes Rat _)

end

end F0.V11
