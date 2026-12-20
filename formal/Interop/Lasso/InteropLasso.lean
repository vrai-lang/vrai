import Lasso.LTLtoTGBA.Pipeline
import InteropLentil
import Pipeline.Props
import Pipeline.FxLive

/-!
# Experimental state-only temporal bridge (#599)

The caller supplies a finite table of state expressions. Indices give Lasso
decidable equality and lawful hashing without adding instances to Typed TLA.
No changes to the driver or the accepted shapes of `Pipeline.Temp.goals`.
-/

namespace InteropLasso

open Pipeline TypedTLA

/-- Fail on missing atoms or unsupported syntax, including every step predicate.
Both branches must translate even under disjunction. -/
def encode (ps : List Expr) : Temp → Option (Lasso.Formula Nat)
  | .state p => if p ∈ ps then some (.atom (ps.idxOf p)) else none
  | .not φ => (encode ps φ).map .not
  | .and φ ψ => do return .and (← encode ps φ) (← encode ps ψ)
  | .or φ ψ => do return .or (← encode ps φ) (← encode ps ψ)
  | .always φ => (encode ps φ).map .always
  | .eventually φ => (encode ps φ).map .eventually
  | _ => none

/-- Check a cover and every table entry, even unused ones. Use the same
Boolean-result check as the existing checker, including under negation. -/
def translate (M : Model) (t : VTree) (ps : List Expr) (φ : Temp) :
    Option (Lasso.Formula Nat) :=
  if coversB M t && ps.all (fun p => goalDefined M t (fun _ => none, .inv p)) then
    encode ps φ
  else none

/-- One valuation per original time index, including stutters. Out-of-range
indices are false and cannot be emitted by a successful encoding. -/
def word (M : Model) (ps : List Expr) (σ : Behavior Val) : Lasso.OmegaWord Nat :=
  fun k i => ps[i]?.any (fun p => stB M (fun _ => none) p (σ k)) = true

variable {M : Model} {t : VTree} {ps : List Expr} {φ : Temp} {f : Lasso.Formula Nat}

/-- Every predicate has a Boolean result throughout every reachable trace.
Thus a failed evaluation cannot become a satisfied negative atom. -/
theorem translate_defined (h : translate M t ps φ = some f) :
    ∀ p ∈ ps, ∀ s, Reachable M.Init M.Next s →
      ∃ b, M.ev (stEnv (fun _ => none) s) p = .ok (.bool b) := by
  unfold translate at h
  split at h
  · rename_i checks
    obtain ⟨hc, hp⟩ := (Bool.and_eq_true _ _).mp checks
    intro p hm s hs
    have ok := List.all_eq_true.mp hp p hm
    simp only [goalDefined] at ok
    have hb := VTree.all_sound ok s (coversB_sound hc s hs)
    split at hb
    · exact ⟨_, by assumption⟩
    · contradiction
  · contradiction

/-- Keep exactly the original initial condition and next-or-stutter traces.
Lentil counts self-loops in raw fairness predicates, so both kinds must be
restricted to state-changing steps. -/
def runs (M : Model) (σ : Behavior Val) : Prop :=
  M.Init (σ 0) ∧ NextOrStutter M.Next σ ∧ ∀ a ∈ M.Fairness,
    if a.strong then Lentil.strong_fairness (NonStutterStep a.act) σ 0
    else Lentil.weak_fairness (NonStutterStep a.act) σ 0

theorem runs_iff (σ : Behavior Val) : runs M σ ↔ M.FairBehavior σ := by
  simp only [runs, Model.FairBehavior, FairBehavior, FairOn.Holds,
    InteropLentil.strong_fairness_iff, InteropLentil.weak_fairness_iff]

private theorem direct_iff (σ : Behavior Val) (h : encode ps φ = some f)
    (box : Bool) (k : Nat) :
    f.directSatisfies ((word M ps σ).drop k) ↔
      φ.Sat M σ (fun _ => none) box k := by
  induction φ generalizing f box k with
  | state p =>
    simp only [encode] at h
    split at h
    · rename_i hp
      cases h
      simp only [Lasso.Formula.directSatisfies, Lentil.exec.drop, Nat.zero_add, word,
        List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hp), List.getElem_idxOf,
        Option.any_some, stB_iff, Temp.Sat]
    · contradiction
  | not φ ih =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa only [Lasso.Formula.directSatisfies, Temp.Sat] using not_congr (ih hg (!box) k)
  | and φ ψ ih jh | or φ ψ ih jh =>
    simp only [encode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g, hg, l, hl, rfl⟩ := h
    simp only [Lasso.Formula.directSatisfies, Temp.Sat, ih hg box, jh hl box]
  | always φ ih =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Lasso.Formula.directSatisfies, Lentil.exec.drop_drop, Temp.Sat, ih hg true]
    constructor
    · intro hall m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact hall j
    · exact fun hall j => hall _ (Nat.le_add_right k j)
  | eventually φ ih =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Lasso.Formula.directSatisfies, Lentil.exec.drop_drop, Temp.Sat, ih hg false]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, Nat.le_add_right k j, hj⟩
    · rintro ⟨m, hm, hsat⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact ⟨j, hsat⟩
  | _ => simp [encode] at h

/-- Lasso's NNF-based satisfaction agrees at every suffix, for either
polarity. Only the reachable part has the Boolean guarantee above. -/
theorem sat_iff (h : translate M t ps φ = some f) (σ : Behavior Val) (box : Bool) (k : Nat) :
    f.satisfies ((word M ps σ).drop k) ↔ φ.Sat M σ (fun _ => none) box k := by
  rw [← Lasso.Formula.directSatisfies_eq_satisfies]
  unfold translate at h
  split at h
  · exact direct_iff σ h box k
  · contradiction

private theorem at_zero (h : translate M t ps φ = some f) (σ : Behavior Val) :
    f.satisfies (word M ps σ) ↔ φ.Sat M σ (fun _ => none) true 0 := by
  simpa only [Lasso.exec_drop_zero] using sat_iff h σ true 0

private theorem guarded (h : encode ps φ = some f) : φ.guarded = true := by
  induction φ generalizing f with
  | not φ ih =>
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih hg
  | and φ ψ ih jh | or φ ψ ih jh =>
    simp only [encode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨g, hg, l, hl, rfl⟩ := h
    simp only [Temp.guarded, ih hg, jh hl, Bool.and_self]
  | _ => first | rfl | simp [encode] at h

/-- Repeating states preserves the translated property. The stutter map
must be unbounded, so this does not license dropping an infinite idle tail. -/
theorem stutter_iff (h : translate M t ps φ = some f) {σ τ : Behavior Val}
    (hr : StutterRefines σ τ) :
    f.satisfies (word M ps σ) ↔ f.satisfies (word M ps τ) := by
  rw [at_zero h, at_zero h]
  unfold translate at h
  split at h
  · exact Temp.sat_stutterRefines hr (guarded h) _ _
  · contradiction

/-- A correspondence for the original verdict, including its possible
vacuity if no fair behaviour exists. Fairness is external to the formula. -/
theorem holds_iff (h : translate M t ps φ = some f) :
    φ.Holds M ↔ ∀ σ, runs M σ → f.satisfies (word M ps σ) := by
  simp only [Temp.Holds, runs_iff, at_zero h]

/-- Positive polarity. The generated TGBA accepts precisely the satisfying
behaviours. Its existence and language both come from the pinned translator. -/
theorem satisfying_automaton (h : translate M t ps φ = some f) :
    ∃ a, Lasso.ltl3ba (f.toNNF true) = some a ∧
      ∀ σ, a.toSpec.accepts (word M ps σ) ↔ φ.Sat M σ (fun _ => none) true 0 := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Lasso.ltl3ba_isSome (f.toNNF true))
  exact ⟨a, ha, fun σ => (Lasso.ltl3ba_accepts _ ha _).trans (at_zero h σ)⟩

/-- The model-checking wrapper translates the negation. Emptiness must be
restricted to words of fair model behaviours, not all words. -/
theorem violation_automaton (h : translate M t ps φ = some f) :
    ∃ a, Lasso.ltl3baFormula f = some a ∧
      (φ.Holds M ↔ ¬ ∃ σ, runs M σ ∧ a.toSpec.accepts (word M ps σ)) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Lasso.ltl3ba_isSome (f.toNNF false))
  refine ⟨a, ha, ?_⟩
  rw [holds_iff h]
  simp only [Lasso.ltl3baFormula_accepts f ha, not_exists, not_and, Classical.not_not]

/-! Translation checks only. No temporal verdict is computed here. -/
private def sample : Model :=
  { init := .ret (.boolLit false), next := .ret (.var "self"), invs := [] }

private def cover : VTree := .node .leaf (.bool false) .leaf

example : translate sample cover [.var "self", .boolLit true]
    (.always (.eventually (.and (.state (.boolLit true)) (.not (.state (.var "self")))))) =
    some (.always (.eventually (.and (.atom 1) (.not (.atom 0))))) := by decide +kernel

example : translate sample cover [.boolLit true, .var "missing"]
    (.or (.state (.boolLit true)) (.not (.state (.var "missing")))) = none := by decide +kernel

example : translate sample cover [.intLit 0] (.not (.state (.intLit 0))) = none := by decide +kernel

example : translate sample .leaf [.boolLit true] (.state (.boolLit true)) = none := by decide +kernel

example : encode [] (.state (.boolLit true)) = none := by decide +kernel

example : encode [.boolLit true] (.always (.step (.boolLit true))) = none := by decide +kernel

end InteropLasso

/-! Audit the bridge and the upstream theorems it applies. -/
#print axioms Lasso.ltl3ba_isSome
#print axioms Lasso.ltl3ba_accepts
#print axioms Lasso.ltl3baFormula_accepts

open Lean Elab Command in
run_cmd
  let ns := `InteropLasso
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if ns.isPrefixOf n then acc.push n else acc
  let mut bad : Array MessageData := #[]
  let mut theorems := 0
  for n in names.qsort Name.lt do
    let axioms := (← collectAxioms n).qsort Name.lt
    unless axioms.all allowed.contains do
      bad := bad.push m!"'{n}' depends on axioms: {axioms.toList}"
    if ((← getEnv).find? n matches some (.thmInfo _)) && !n.isInternalDetail then
      theorems := theorems + 1
      if axioms.isEmpty then logInfo m!"'{n}' does not depend on any axioms"
      else logInfo m!"'{n}' depends on axioms: {axioms.toList}"
  if theorems == 0 then throwError "no theorem in namespace {ns}"
  unless bad.isEmpty do
    throwError "axioms other than {allowed}:{indentD (MessageData.joinSep bad.toList "\n")}"
