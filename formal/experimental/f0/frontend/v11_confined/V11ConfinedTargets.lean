import V11ConfinedFast
import V11ConfinedQuote
import CanonicalQuote
import ConfinedStatementV11

/-!
# What a constraint does to each kind of property

The models of `controls/confined.spock`, each with what the kernel proves of it. `controls.py` compiles this beside the exported
graph and what `V11ConfinedSearch` proposes. The states are written out here, so that what a claim shows can be read.
-/

namespace F0.V11.ConfinedTargets
open ConfinedStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def graph : Surface.Graph := inputGraph% "confined.json"

/-- The state with this `x`. -/
def x (n : Int) : V := .con 0 [.int n]

/-- What the older statement says of every property. -/
def askedOf (m : String) : List (Occurrence × AskedT) :=
  match answers graph m with
  | .ok (_, as) => as.map (·.brief)
  | .error _ => []

/-- What becomes of every property here. -/
def boundsOf (m : String) : List (Occurrence × AskedQ) :=
  match confined graph m with
  | .ok (_, as) => as.map (·.brief)
  | .error _ => []

/-- The claim about a model without step properties and requests. -/
abbrev Says (m : String) (scope : SourceDraft.Scope) (constraints : List SourceDraft.Setting) (out : Outcome) : Prop :=
  Claim graph m scope constraints none [] (pendingOf graph m out) (askedOf m) (boundsOf m) out

local macro "bound% " : term => `(⟨kernel_rfl%, kernel_rfl%⟩)
local macro "says% " proof:term:max : term => `(claim kernel_rfl% $proof)

/-- The states and the first property, by a list of the states and a certificate. -/
local macro "first% " bound:term:max all:term:max p:term:max : term =>
  `(closedQ (all := $all) (p := $p) $bound ⟨rfl, rfl⟩ kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%)

/-- And then one more. -/
local macro "and% " bound:term:max all:term:max older:term:max p:term:max : term =>
  `(holdsQ (all := $all) (p := $p) $bound $older
    (insideC kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%)

/-! ## Start 0, only the move from 0 to 1, and the constraint x = 0 -/

def exits : ConfinedContext := confined% "confined.json" "exits"
theorem exits_bound : BoundQ graph "exits" exits.base.scope exits := bound%
theorem exits_read : boundsOf "exits" = [(⟨3, 0⟩, .selected [.invariant])] := kernel_rfl%

/-- **always(x = 0) fails on the exit**, at a state that the constraint excludes. -/
theorem exits_broken : BrokenQ graph "exits" exits.base.scope ⟨3, 0⟩ [x 1, x 0] := violationQ exits_bound kernel_rfl%
theorem exits_claim : Says "exits" .Full [("constraints", 2)] (.broken ⟨3, 0⟩ [x 1, x 0]) := says% exits_broken

/-- The state after the exit is outside of the constraints. -/
theorem exits_excluded : exits.context.lets (some (x 0)) (x 1) = .ok false := kernel_rfl%

def stutters : ConfinedContext := confined% "confined.json" "stutters"
theorem stutters_bound : BoundQ graph "stutters" stutters.base.scope stutters := bound%
theorem stutters_read : boundsOf "stutters" = [(⟨3, 0⟩, .selected [.live])] := kernel_rfl%

/-- **eventually(x = 1) fails by stuttering at 0**, and the exit to 1 does not count. -/
theorem stutters_refuted : RefutedQ graph "stutters" stutters.base.scope ⟨3, 0⟩ ⟨[], x 0, []⟩ :=
  lassoQ stutters_bound kernel_rfl%
theorem stutters_claim : Says "stutters" .Full [("constraints", 2)] (.refuted ⟨3, 0⟩ ⟨[], x 0, []⟩) := says% stutters_refuted

def unfair : ConfinedContext := confined% "confined.json" "unfair"
theorem unfair_bound : BoundQ graph "unfair" unfair.base.scope unfair := bound%

/-- **With weak fairness of the move no fair behavior goes on from 0, so no property holds.** The move is enabled there, though its
one result is excluded. -/
theorem unfair_nothing : ∀ scope k ks, k ∈ ks → ¬ SafeQ graph "unfair" scope ks :=
  nothingQ (tr := stuckTrace% "confined_unfair.cert.json") (d := stuckDead% "confined_unfair.cert.json") unfair_bound kernel_rfl%

/-- Nor does it fail: the behavior that stutters is not fair. -/
theorem unfair_stutter : unfair.fairly ⟨[], x 0, []⟩ = false ∧ stutters.fairly ⟨[], x 0, []⟩ = true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def unfair_state : ConfinedContext := confined% "confined.json" "unfair_state"
theorem unfair_state_bound : BoundQ graph "unfair_state" unfair_state.base.scope unfair_state := bound%

/-- The same for a property about states alone, which is true of every state. The engine says that it holds. -/
theorem unfair_state_nothing : ∀ scope k ks, k ∈ ks → ¬ SafeQ graph "unfair_state" scope ks :=
  nothingQ (tr := stuckTrace% "confined_unfair_state.cert.json") (d := stuckDead% "confined_unfair_state.cert.json")
    unfair_state_bound kernel_rfl%

def known : ConfinedContext := confined% "confined.json" "known"
theorem known_bound : BoundQ graph "known" known.base.scope known := bound%
theorem known_read : boundsOf "known" =
    [(⟨3, 0⟩, .selected [.invariant]), (⟨3, 1⟩, .selected [.initial]), (⟨3, 2⟩, .selected [.live])] := kernel_rfl%
def knownStates : Tree := tree% "confined_known.cert.json"

/-- What is true at the exit too holds. So does x = 0 ==> always(x = 0), which is not split and is about the behaviors within. -/
theorem known_holds : SafeQ graph "known" known.base.scope [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩] :=
  and% known_bound knownStates (and% known_bound knownStates
    (first% known_bound knownStates (within% "confined_known.cert.json" "3.2"))
    (within% "confined_known.cert.json" "3.1")) (within% "confined_known.cert.json" "3.0")
theorem known_claim : Says "known" .Full [("constraints", 2)] (.holds [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩]) := says% known_holds

/-! ## Two starts, 0 and an excluded 9 -/

def starts : ConfinedContext := confined% "confined.json" "starts"
theorem starts_bound : BoundQ graph "starts" starts.base.scope starts := bound%

/-- **The excluded start breaks both**, the one about starts and the one about states. A failure leaves the other open. -/
theorem starts_initial : BrokenQ graph "starts" starts.base.scope ⟨3, 0⟩ [x 9] := violationQ starts_bound kernel_rfl%
theorem starts_invariant : BrokenQ graph "starts" starts.base.scope ⟨3, 1⟩ [x 9] := violationQ starts_bound kernel_rfl%
theorem starts_excluded : starts.context.lets none (x 9) = .ok false := kernel_rfl%
theorem starts_claim : Says "starts" (.Projected ("properties", 3) []) [("constraints", 2)] (.broken ⟨3, 0⟩ [x 9]) :=
  says% starts_initial

def starts_live : ConfinedContext := confined% "confined.json" "starts_live"
theorem starts_live_bound : BoundQ graph "starts_live" starts_live.base.scope starts_live := bound%

/-- **No behavior begins at the excluded start**, so a part about the behaviors holds. -/
theorem starts_live_holds : SafeQ graph "starts_live" starts_live.base.scope [⟨3, 0⟩] :=
  first% starts_live_bound (tree% "confined_starts_live.cert.json") (within% "confined_starts_live.cert.json" "3.0")

/-! ## A predicate without a value at the exit -/

def undefined_ : ConfinedContext := confined% "confined.json" "undefined"
theorem undefined_bound : BoundQ graph "undefined" undefined_.base.scope undefined_ := bound%

/-- It has no value there, so it neither holds nor fails. -/
theorem undefined_open : ∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeQ graph "undefined" scope ks := by
  rintro scope ks mem ⟨c, b, _, holds⟩
  cases Except.ok.inj (undefined_bound.1.symm.trans b.1)
  obtain ⟨j, hj, _, h⟩ := holds _ mem
  have one : ∀ j ∈ undefined_.judged, ∀ v ∈ undefined_.base.starts, ∀ w ∈ legal.steps undefined_.base v,
      ∃ p, .invariant p ∈ j.duties ∧ admitted undefined_.context none v = true ∧ said (j.now p w) = false := by
    have := (kernel_rfl% : (undefined_.judged.all fun j => undefined_.base.starts.all fun v =>
      (legal.steps undefined_.base v).all fun w => admitted undefined_.context none v && match j.duties with
        | [.invariant p] => !said (j.now p w)
        | _ => false) = true)
    simp only [List.all_eq_true, Bool.and_eq_true] at this
    intro j hj v hv w hw
    obtain ⟨ok, h⟩ := this j hj v hv w hw
    split at h
    · rename_i p e
      exact ⟨p, by rw [e]; simp, ok, by simpa using h⟩
    · cases h
  obtain ⟨v, hv, ok⟩ := h.begins
  have some : (undefined_.base.starts.all fun v => !(legal.steps undefined_.base v).isEmpty) = true := kernel_rfl%
  have some := List.all_eq_true.mp some v hv
  obtain ⟨w, ws, e⟩ : ∃ w ws, legal.steps undefined_.base v = w :: ws := by
    cases e : legal.steps undefined_.base v with
    | nil => simp [e] at some
    | cons w ws => exact ⟨w, ws, rfl⟩
  have hw : w ∈ legal.steps undefined_.base v := by simp [e]
  obtain ⟨p, hp, _, no⟩ := one j hj v hv w hw
  have yes := (h.owed _ hp).2 v (.start hv ok) |>.2 w (mem_steps_iff.mp hw)
  rw [said_iff.mpr yes] at no
  cases no

/-! ## Around 0, 1, 2 under a fairness, with a way out at 2 -/

def circles : ConfinedContext := confined% "confined.json" "circles"
theorem circles_bound : BoundQ graph "circles" circles.base.scope circles := bound%
theorem circles_read : boundsOf "circles" = [(⟨4, 0⟩, .selected [.live]), (⟨4, 1⟩, .selected [.live]),
    (⟨4, 2⟩, .selected [.invariant, .live]), (⟨4, 3⟩, .selected [.live])] := kernel_rfl%
def circlesStates : Tree := tree% "confined_circles.cert.json"

/-- **eventually(always(x < 3)) holds, though a step leads to 9**: the always is not split, so it follows the admitted steps. -/
theorem circles_holds : SafeQ graph "circles" circles.base.scope [⟨4, 0⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 3⟩] :=
  and% circles_bound circlesStates (and% circles_bound circlesStates (and% circles_bound circlesStates
    (first% circles_bound circlesStates (within% "confined_circles.cert.json" "4.3"))
    (within% "confined_circles.cert.json" "4.2")) (within% "confined_circles.cert.json" "4.1"))
    (within% "confined_circles.cert.json" "4.0")
theorem circles_claim : Says "circles" .Full [("constraints", 2)] (.holds [⟨4, 0⟩, ⟨4, 1⟩, ⟨4, 2⟩, ⟨4, 3⟩]) :=
  says% circles_holds

def circles_out : ConfinedContext := confined% "confined.json" "circles_out"
theorem circles_out_bound : BoundQ graph "circles_out" circles_out.base.scope circles_out := bound%

/-- **always(x < 3) by itself fails on the same step**, and so does the property of the steps. -/
theorem circles_out_state : BrokenQ graph "circles_out" circles_out.base.scope ⟨4, 0⟩ [x 9, x 2, x 1, x 0] :=
  violationQ circles_out_bound kernel_rfl%
theorem circles_out_step : BrokenQ graph "circles_out" circles_out.base.scope ⟨4, 1⟩ [x 9, x 2, x 1, x 0] :=
  violationQ circles_out_bound kernel_rfl%

def circles_unfair : ConfinedContext := confined% "confined.json" "circles_unfair"
theorem circles_unfair_bound : BoundQ graph "circles_unfair" circles_unfair.base.scope circles_unfair := bound%
theorem circles_unfair_refuted : RefutedQ graph "circles_unfair" circles_unfair.base.scope ⟨4, 0⟩ ⟨[], x 0, []⟩ :=
  lassoQ circles_unfair_bound kernel_rfl%

/-! ## A constraint on the steps, which excludes the one from 2 to 0 -/

def barred : ConfinedContext := confined% "confined.json" "barred"
theorem barred_bound : BoundQ graph "barred" barred.base.scope barred := bound%
theorem barred_read : boundsOf "barred" =
    [(⟨3, 0⟩, .selected [.step]), (⟨3, 1⟩, .selected [.live]), (⟨3, 2⟩, .selected [.step])] := kernel_rfl%

theorem barred_holds : SafeQ graph "barred" barred.base.scope [⟨3, 0⟩] :=
  first% barred_bound (tree% "confined_barred.cert.json") (within% "confined_barred.cert.json" "3.0")

/-- The step back is excluded, so after 2 nothing but a stutter comes. -/
theorem barred_refuted : RefutedQ graph "barred" barred.base.scope ⟨3, 1⟩ ⟨[x 0, x 1], x 2, []⟩ :=
  lassoQ barred_bound kernel_rfl%

/-- **A step property is judged on the excluded step.** -/
theorem barred_broken : BrokenQ graph "barred" barred.base.scope ⟨3, 2⟩ [x 0, x 2, x 1, x 0] := violationQ barred_bound kernel_rfl%
theorem barred_excluded : barred.context.lets (some (x 2)) (x 0) = .ok false := kernel_rfl%

/-! ## A fair behavior beside a state without one -/

def alone : ConfinedContext := confined% "confined.json" "alone"
theorem alone_bound : BoundQ graph "alone" alone.base.scope alone := bound%

/-- **A checked fair counterexample stands alone**: nothing goes on fairly from 1, and the stutter at 0 still refutes. -/
theorem alone_refuted : RefutedQ graph "alone" alone.base.scope ⟨4, 0⟩ ⟨[], x 0, []⟩ := lassoQ alone_bound kernel_rfl%
theorem alone_nothing : ∀ scope k ks, k ∈ ks → ¬ SafeQ graph "alone" scope ks :=
  nothingQ (tr := stuckTrace% "confined_alone.cert.json") (d := stuckDead% "confined_alone.cert.json") alone_bound kernel_rfl%
theorem alone_claim : Says "alone" .Full [("constraints", 2)] (.refuted ⟨4, 0⟩ ⟨[], x 0, []⟩) := says% alone_refuted

/-! ## What is not judged stays open -/

def unsupported : ConfinedContext := confined% "confined.json" "unsupported"
theorem unsupported_bound : BoundQ graph "unsupported" unsupported.base.scope unsupported := bound%
theorem unsupported_holds : SafeQ graph "unsupported" unsupported.base.scope [⟨4, 1⟩] :=
  first% unsupported_bound (tree% "confined_unsupported.cert.json") (within% "confined_unsupported.cert.json" "4.1")

/-- `properties` and `fairness` stay omitted, so this is not full. -/
theorem unsupported_claim : Says "unsupported" (.Projected ("fairness", 3) [("properties", 4)]) [("constraints", 2)]
    (.holds [⟨4, 1⟩]) := says% unsupported_holds

/-- Without a constraint nothing is judged here. -/
theorem free_read : boundsOf "free" = [(⟨3, 0⟩, .free)] := kernel_rfl%

def empty : ConfinedContext := confined% "confined.json" "empty"
theorem empty_bound : BoundQ graph "empty" empty.base.scope empty := bound%

/-- **Without an admitted start nothing holds.** -/
theorem empty_nothing : ∀ scope k ks, k ∈ ks → ¬ SafeQ graph "empty" scope ks := by
  rintro scope k ks mem ⟨c, b, _, holds⟩
  cases Except.ok.inj (empty_bound.1.symm.trans b.1)
  obtain ⟨_, _, _, h⟩ := holds k mem
  obtain ⟨v, hv, ok⟩ := h.begins
  have none := List.all_eq_true.mp
    (kernel_rfl% : (empty.base.starts.all fun v => !admitted empty.context Option.none v) = true) v hv
  rw [admitted_iff.mpr ok] at none
  cases none

end F0.V11.ConfinedTargets
