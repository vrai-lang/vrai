import InteropLasso
import Lasso.DijkstraCheck

/-!
# Experimental control for #599

A latch settles even if it stutters forever. Changing just the update to
negation allows an alternating execution. Neither model has fairness
assumptions. The property is a disjunction of two eventual stabilizations.
-/

namespace InteropLasso.Controls

open Pipeline TypedTLA

def model (toggle : Bool) : Model :=
  { init := .ret (.boolLit false)
    next := .ret (if toggle then .not (.var "self") else .boolLit true)
    invs := [] }

def settles : Temp :=
  .or (.eventually (.always (.state (.var "self"))))
      (.eventually (.always (.not (.state (.var "self")))))

def cover : VTree := .node .leaf (.bool false) (.node .leaf (.bool true) .leaf)

def formula : Lasso.Formula Nat :=
  .or (.eventually (.always (.atom 0))) (.eventually (.always (.not (.atom 0))))

theorem translated (toggle : Bool) :
    translate (model toggle) cover [.var "self"] settles = some formula := by
  cases toggle <;> decide +kernel

theorem refused (toggle : Bool) (t : VTree) (fuel : Nat) :
    settles.goals (model toggle) (fun _ => none) = none ∧
    checkProp (model toggle) t fuel settles = false := by
  refine ⟨rfl, ?_⟩
  simp only [checkProp, checkPropIn, show settles.goals (model toggle) (fun _ => none) = none
    from rfl, Bool.and_false]

/-- Include a self-loop at every state, even when a real step is enabled. -/
def succ (toggle b : Bool) : Array Bool := #[b, if toggle then !b else true]

def label (b : Bool) : Std.HashSet Nat := if b then {0} else {}

def liftPath (τ : Nat → Bool) : Behavior Val := fun i => .bool (τ i)

private theorem step (toggle b : Bool) (v : Val) :
    ((model toggle).Next (.bool b) v ∨ v = .bool b) ↔
      ∃ c ∈ Lasso.totalizeSucc (succ toggle) b, v = .bool c := by
  have next : (model toggle).evA (Model.env (.bool b)) (model toggle).next =
      ([.bool (if toggle then !b else true)], false) := by
    cases toggle <;> cases b <;> rfl
  simp [Model.Next, next, Lasso.totalizeSucc, succ, or_comm]

theorem paths (toggle : Bool) (σ : Behavior Val) :
    runs (model toggle) σ ↔
      ∃ τ, Lasso.Sys.IsRun (succ toggle) [false] τ ∧ σ = liftPath τ := by
  have init : (model toggle).Init (σ 0) ↔ σ 0 = .bool false :=
    List.mem_singleton
  have fair : (model toggle).Fairness = [] := rfl
  simp only [runs, init, fair, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨h0, hn⟩
    have binary (n : Nat) : ∃ b, σ n = .bool b := by
      induction n with
      | zero => exact ⟨false, h0⟩
      | succ k ih =>
        obtain ⟨b, hb⟩ := ih
        obtain ⟨c, _, hc⟩ := (step toggle b _).mp (hb ▸ hn k)
        exact ⟨c, hc⟩
    obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice binary
    refine ⟨τ, ⟨List.mem_singleton.mpr (Val.bool.inj ((hτ 0).symm.trans h0)), ?_⟩, funext hτ⟩
    intro k
    obtain ⟨c, hc, he⟩ := (step toggle (τ k) _).mp (hτ k ▸ hn k)
    rwa [Val.bool.inj ((hτ (k + 1)).symm.trans he)]
  · rintro ⟨τ, ⟨h0, hn⟩, rfl⟩
    exact ⟨congrArg Val.bool (List.mem_singleton.mp h0),
      fun k => (step toggle (τ k) _).mpr ⟨_, hn k, rfl⟩⟩

def traceWord (τ : Nat → Bool) : Lasso.OmegaWord Nat := fun k i => i ∈ label (τ k)

private theorem letters (toggle : Bool) (τ : Nat → Bool) :
    word (model toggle) [.var "self"] (liftPath τ) = traceWord τ := by
  funext k i
  apply propext
  have read (b : Bool) : stB (model toggle) (fun _ => none) (.var "self") (.bool b) = b := by
    cases b <;> rfl
  simp only [word, liftPath, traceWord]
  cases i <;> simp [read, label] <;> split <;> simp_all

/-- Read the language of the actual violation automaton through the
upstream NNF theorem. A violating path visits both values infinitely often. -/
theorem no_oscillation (toggle : Bool) :
    settles.Holds (model toggle) ↔
      ¬ ∃ τ, Lasso.Sys.IsRun (succ toggle) [false] τ ∧
        (∀ k, ∃ j, τ (k + j) = false) ∧ (∀ k, ∃ j, τ (k + j) = true) := by
  obtain ⟨a, ha, h⟩ := violation_automaton (translated toggle)
  rw [h]
  have lang (τ : Nat → Bool) :
      a.toSpec.accepts (word (model toggle) [.var "self"] (liftPath τ)) ↔
      (∀ k, ∃ j, τ (k + j) = false) ∧ (∀ k, ∃ j, τ (k + j) = true) := by
    rw [Lasso.ltl3ba_accepts (formula.toNNF false) ha, letters]
    change (Lasso.NNF.and (.always (.eventually (.nprop 0)))
      (.always (.eventually (.prop 0)))).satisfies (traceWord τ) ↔ _
    have mem (b : Bool) : 0 ∈ label b ↔ b = true := by cases b <;> simp [label]
    simp only [Lasso.NNF.satisfies_and, Lasso.NNF.satisfies_always,
      Lasso.NNF.satisfies_eventually, Lasso.NNF.satisfies_nprop, Lasso.NNF.satisfies_prop,
      Lentil.exec.drop_drop, Lentil.exec.drop, Nat.zero_add]
    simp only [traceWord, mem, Bool.not_eq_true]
  apply not_congr
  constructor
  · rintro ⟨σ, hr, hv⟩
    obtain ⟨τ, ht, rfl⟩ := (paths toggle σ).mp hr
    exact ⟨τ, ht, (lang τ).mp hv⟩
  · rintro ⟨τ, ht, hv⟩
    exact ⟨_, (paths toggle _).mpr ⟨τ, ht, rfl⟩, (lang τ).mpr hv⟩

/-- The positive model has a fair behaviour even if it never takes a step. -/
theorem nonvacuous : (model false).FairBehavior (fun _ => .bool false) := by
  apply (runs_iff _).mp
  exact (paths false _).mpr ⟨fun _ => false, ⟨by simp, fun _ => by simp [Lasso.totalizeSucc, succ]⟩, rfl⟩

theorem positive : settles.Holds (model false) := by
  rw [no_oscillation]
  rintro ⟨τ, hr, hfalse, htrue⟩
  obtain ⟨k, hk⟩ := htrue 0
  obtain ⟨j, hj⟩ := hfalse (0 + k)
  have stays (n : Nat) : τ (0 + k + n) = true := by
    induction n with
    | zero => exact hk
    | succ n ih =>
      have stepMem := hr.2 (0 + k + n)
      rw [ih] at stepMem
      simpa [Lasso.totalizeSucc, succ, Nat.add_assoc] using stepMem
  exact Bool.false_ne_true (hj.symm.trans (stays j))

def alternating : Nat → Bool
  | 0 => false
  | n + 1 => !alternating n

theorem negative : ¬ settles.Holds (model true) := by
  apply fun h => (no_oscillation true).mp h ?_
  refine ⟨alternating, ⟨by simp [alternating], ?_⟩, ?_, ?_⟩
  · intro n
    simp [Lasso.totalizeSucc, succ, alternating]
  · intro k
    cases h : alternating k
    · exact ⟨0, h⟩
    · exact ⟨1, by simp [alternating, h]⟩
  · intro k
    cases h : alternating k
    · exact ⟨1, by simp [alternating, h]⟩
    · exact ⟨0, h⟩

/-- The same graph and labelling support either verdict for *any*
successfully translated formula over this table. The fair checker receives
no extra acceptance obligations because these models declare none. -/
def empty (toggle : Bool) (f : Lasso.Formula Nat) : Bool :=
  match Lasso.modelCheckTGBAFair f [] [false] (succ toggle) label with
  | .empty _ => true
  | .nonEmpty _ _ => false

theorem empty_iff (toggle : Bool) {φ : Temp} {f : Lasso.Formula Nat}
    (h : translate (model toggle) cover [.var "self"] φ = some f) :
    empty toggle f = true ↔ φ.Holds (model toggle) := by
  have finite : Lasso.FiniteReach [false] (succ toggle) :=
    Lasso.FiniteReach.of_forall_mem [false, true] (by intro b; cases b <;> simp)
  rw [holds_iff h]
  unfold empty
  split
  · rename_i n result
    refine ⟨fun _ σ hr => ?_, fun _ => rfl⟩
    obtain ⟨τ, ht, rfl⟩ := (paths toggle σ).mp hr
    rw [letters, ← Lasso.Formula.directSatisfies_eq_satisfies]
    exact Lasso.modelCheckTGBAFair_empty_unsat f [] [false] (succ toggle) label finite
      Lasso.dijkstraTChecker result τ ht (by simp)
  · rename_i stem loop result
    obtain ⟨τ, ht, _, hv⟩ := Lasso.modelCheckTGBAFair_nonEmpty_sat f [] [false] (succ toggle)
      label finite Lasso.dijkstraTChecker result
    refine ⟨fun he => (Bool.false_ne_true he).elim, fun hall => ?_⟩
    have hs := hall (liftPath τ) ((paths toggle _).mpr ⟨τ, ht, rfl⟩)
    rw [letters, ← Lasso.Formula.directSatisfies_eq_satisfies] at hs
    exact (hv hs).elim

/-- Kernel proof of the two executable verdicts without trusting evaluation. -/
theorem verdicts : empty false formula = true ∧ empty true formula = false :=
  ⟨(empty_iff false (translated false)).mpr positive,
    Bool.eq_false_iff.mpr fun h => negative ((empty_iff true (translated true)).mp h)⟩

-- Also exercise the actual implementation. These are build checks only.
#guard empty false formula
#guard !empty true formula

end InteropLasso.Controls

#print axioms InteropLasso.Controls.refused
#print axioms InteropLasso.Controls.translated
#print axioms InteropLasso.Controls.nonvacuous
#print axioms InteropLasso.Controls.positive
#print axioms InteropLasso.Controls.negative
#print axioms InteropLasso.Controls.empty_iff
#print axioms InteropLasso.Controls.verdicts
