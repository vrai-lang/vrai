import V11ConfinedTargets

/-!
# Certificates that must not pass

Each control changes one thing in what passes in `V11ConfinedTargets`, or asks for the opposite, and the kernel finds that it does
not pass. `controls.py` changes the rules themselves.
-/

namespace F0.V11.ConfinedControls
open ConfinedTargets
set_option Elab.async false
set_option maxRecDepth 65536

def one : Occurrence := ⟨3, 0⟩

/-! ## A trace -/

/-- The property is true at the admitted state, so the trace has to go on to the exit. -/
theorem before_the_exit : brokenQ exits one [x 0] = false := kernel_rfl%
/-- No step leads there. -/
theorem no_such_step : brokenQ exits one [x 2, x 0] = false := kernel_rfl%
theorem no_such_start : brokenQ exits one [x 1] = false := kernel_rfl%
/-- A trace does not go on from an excluded state. -/
theorem through_the_outside : brokenQ exits one [x 1, x 1, x 0] = false ∧ brokenQ starts ⟨3, 1⟩ [x 9, x 9] = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩
/-- A part about the starts fails at no other place. -/
theorem not_a_start : brokenQ known ⟨3, 1⟩ [x 1, x 0] = false := kernel_rfl%
/-- What is about the behaviors does not fail at the end of a trace. -/
theorem no_end_of_a_behavior : brokenQ stutters one [x 0] = false ∧ brokenQ stutters one [x 1, x 0] = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem no_value_no_failure : brokenQ undefined_ one [x 1, x 0] = false := kernel_rfl%
theorem another_property : brokenQ exits ⟨3, 1⟩ [x 1, x 0] = false := kernel_rfl%

/-! ## A lasso -/

/-- The exit is no step of a behavior, and no behavior begins at the excluded start. -/
theorem over_the_exit : refutedQ stutters one ⟨[x 0], x 1, []⟩ = false ∧ refutedQ starts_live one ⟨[], x 9, []⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩
/-- The formula is false on it, and it is a behavior. Only the constraint on the step excludes it. -/
theorem around_the_bar : refutedQ barred ⟨3, 1⟩ ⟨[], x 0, [x 1, x 2]⟩ = false ∧
    refutedQ barred ⟨3, 1⟩ ⟨[x 0, x 1], x 2, []⟩ = true := ⟨kernel_rfl%, kernel_rfl%⟩
/-- The same stutter refutes without the fairness and not with it. -/
theorem an_unfair_stutter : refutedQ circles_unfair ⟨4, 0⟩ ⟨[], x 0, []⟩ = true ∧ refutedQ circles ⟨4, 0⟩ ⟨[], x 0, []⟩ = false ∧
    refutedQ unfair one ⟨[], x 0, []⟩ = false := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
/-- The formula has to fail on it. -/
theorem a_behavior_that_keeps_it : refutedQ circles ⟨4, 0⟩ ⟨[], x 0, [x 1, x 2]⟩ = false := kernel_rfl%

/-! ## A proof -/

def kept : KeptQ := within% "confined_known.cert.json" "3.2"
theorem kept_passes : provesQ known ⟨3, 2⟩ knownStates kept = true := kernel_rfl%

/-- Without a way for each state. -/
theorem without_ways : provesQ known ⟨3, 2⟩ knownStates { kept with ways := .leaf } = false := kernel_rfl%
/-- Without the proof of its part, or with one too many. -/
theorem without_its_part : provesQ known ⟨3, 2⟩ knownStates { kept with dead := [] } = false ∧
    provesQ known ⟨3, 2⟩ knownStates { kept with dead := kept.dead ++ kept.dead } = false := ⟨kernel_rfl%, kernel_rfl%⟩
/-- With a product that lacks its arcs or its nodes. -/
theorem without_the_graph :
    provesQ known ⟨3, 2⟩ knownStates { kept with dead := kept.dead.map ({ · with nodes := .leaf, arcs := [] }) } = false :=
  kernel_rfl%
/-- What proves one property is no proof of another. -/
theorem of_another : provesQ circles ⟨4, 1⟩ circlesStates (within% "confined_circles.cert.json" "4.0") = false := kernel_rfl%

def response : KeptQ := within% "confined_circles.cert.json" "4.1"

-- Treat each state as its own group. The existing suffix graph carries
-- every concrete edge, including the stutter omitted in missing_grouped_stutter.
theorem grouped_response :
    provesQ circles ⟨4, 1⟩ circlesStates
      { response with dead := response.dead.map ({ · with grouped := true }) } = true :=
  kernel_rfl%

/-- The trigger of two_then_zero is false at the sole start. An empty suffix graph would pass
    there, but must fail when the behavior reaches two. -/
theorem missing_later_trigger :
    provesQ circles ⟨4, 1⟩ circlesStates { response with dead := [⟨.leaf, [], .done, false⟩] } = false := kernel_rfl%

/-- Keep every start node but pretend the quotient has no arcs. Its empty graph
    passes in isolation. The stutter at two must still be checked. -/
theorem missing_grouped_stutter :
    provesQ circles ⟨4, 1⟩ circlesStates
      { response with dead := response.dead.map ({ · with grouped := true, arcs := [], empty := .done }) } = false :=
  kernel_rfl%

/-- A way over the excluded step is none, and neither is an unfair loop. -/
theorem no_way_out : leadsQ unfair .leaf (x 0) (.loop ⟨[], x 0, []⟩) = false ∧
    leadsQ alone (.node .leaf (x 9) (.loop ⟨[], x 9, []⟩) .leaf) (x 1) (.step 1 (x 9)) = false ∧
    leadsQ circles .leaf (x 0) (.loop ⟨[], x 0, [x 1, x 2]⟩) = true := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- **No certificate passes** where the property fails or no fair behavior goes on. -/
theorem never_exits (ks) (mem : one ∈ ks) : ¬ SafeQ ConfinedTargets.graph "exits" exits.base.scope ks :=
  fun s => exclusiveQ s mem exits_broken
theorem never_stutters (ks) (mem : one ∈ ks) : ¬ SafeQ ConfinedTargets.graph "stutters" stutters.base.scope ks :=
  fun s => exclusiveQ_loop s mem stutters_refuted

/-! ## A claim -/

open ConfinedStatementV11 in
/-- A claim within constraints cannot leave them out, and one that leaves a property open cannot be full. -/
theorem no_other_scope :
    describes ConfinedTargets.graph "known" .Full [] none [] (askedOf "known") (boundsOf "known") known.base.scope
      (.holds [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩]) = false ∧
    describes ConfinedTargets.graph "known" .Full [("constraints", 2)] none [] (askedOf "known") (boundsOf "known") known.base.scope
      (.holds [⟨3, 0⟩]) = false ∧
    describes ConfinedTargets.graph "unsupported" .Full [("constraints", 2)] none [] (askedOf "unsupported") (boundsOf "unsupported")
      unsupported.base.scope (.holds [⟨4, 1⟩]) = false ∧
    describes ConfinedTargets.graph "starts" .Full [("constraints", 2)] none [] (askedOf "starts") (boundsOf "starts") starts.base.scope
      (.broken ⟨3, 0⟩ [x 9]) = false := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

end F0.V11.ConfinedControls
