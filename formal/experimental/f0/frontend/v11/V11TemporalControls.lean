import V11TemporalQuote
import V11TemporalSplit
import CanonicalQuote
import TemporalStatementV11

/-!
# Ways a temporal verdict could be wrong, misplaced or empty

Each is refuted for a model of `controls/temporal/cases.spock`, as `readT` reads it. `controls/temporal/run.py`
compiles this beside the exported graphs and what `V11TemporalSearch` proposes, and compares each model with the
Rust engine. The lassos here are written by hand.
-/

namespace F0.V11.TemporalControls
open TemporalStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "cases.json"
def swap : Surface.Graph := inputGraph% "swap.json"

def at' (x : Int) : V := .con 0 [.int x]

/-- A behavior through states by their numbers: the stem, and then the loop. -/
def lasso (stem : List Int) (head : Int) (tail : List Int) : Loop V := ⟨stem.map at', at' head, tail.map at'⟩

/-- The states 0, 1 and 3, those with 2, and those of `trapped`. -/
def three : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1) (.node .leaf (at' 3) .leaf)
def four : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1) (.node (.node .leaf (at' 2) .leaf) (at' 3) .leaf)
def two : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1) .leaf

def arrives : TemporalContext := temporal% "cases.json" "arrives"
def leads : TemporalContext := temporal% "cases.json" "leads"
def leadsFirst : TemporalContext := temporal% "cases.json" "leads_first"
def otherName : TemporalContext := temporal% "cases.json" "other_name"
def namedFairness : TemporalContext := temporal% "cases.json" "named_fairness"
def stays : TemporalContext := temporal% "cases.json" "stays"
def initially : TemporalContext := temporal% "cases.json" "initial"
def stability : TemporalContext := temporal% "cases.json" "stability"
def connected : TemporalContext := temporal% "cases.json" "connected"
def faultyElsewhere : TemporalContext := temporal% "cases.json" "faulty_elsewhere"
def refines : TemporalContext := temporal% "cases.json" "refines"
def refinesFair : TemporalContext := temporal% "cases.json" "refines_fair"
def pending : TemporalContext := temporal% "cases.json" "pending"
def askedFairness : TemporalContext := temporal% "cases.json" "asked_fairness"
def missingFairness : TemporalContext := temporal% "cases.json" "missing_fairness"
def late : TemporalContext := temporal% "cases.json" "late"
def idle : TemporalContext := temporal% "cases.json" "idle"
def subcycle : TemporalContext := temporal% "cases.json" "subcycle"
def leadsLate : TemporalContext := temporal% "cases.json" "leads_late"
def twice : TemporalContext := temporal% "cases.json" "twice"
def trapped : TemporalContext := temporal% "cases.json" "trapped"
def trappedInvariant : TemporalContext := temporal% "cases.json" "trapped_invariant"
def trappedFails : TemporalContext := temporal% "cases.json" "trapped_fails"
def initialFails : TemporalContext := temporal% "cases.json" "initial_fails"
def invariantFails : TemporalContext := temporal% "cases.json" "invariant_fails"
def recurs : TemporalContext := temporal% "cases.json" "recurs"
def inline : TemporalContext := temporal% "cases.json" "inline"
def partly : TemporalContext := temporal% "cases.json" "partly"
def faulty : TemporalContext := temporal% "cases.json" "faulty"
def faultyFairness : TemporalContext := temporal% "cases.json" "faulty_fairness"
def pendingFairness : TemporalContext := temporal% "cases.json" "pending_fairness"
def pendingView : TemporalContext := temporal% "cases.json" "pending_view"
def constrained : TemporalContext := temporal% "cases.json" "constrained"
def stepConstrained : TemporalContext := temporal% "cases.json" "step_constrained"
def invariantFirst : TemporalContext := temporal% "cases.json" "invariant_first"
def stepFirst : TemporalContext := temporal% "cases.json" "step_first"
def refinementFirst : TemporalContext := temporal% "cases.json" "refinement_first"
def unasked : TemporalContext := temporal% "cases.json" "unasked"
def reduced : TemporalContext := temporal% "swap.json" "reduced"

/-- The context is what the source reads as, under the scope of its states. -/
abbrev Bound (m : String) (c : TemporalContext) : Prop := BoundT subject m c.base.scope c

theorem arrivesBound : Bound "arrives" arrives := ⟨kernel_rfl%, rfl⟩
theorem leadsBound : Bound "leads" leads := ⟨kernel_rfl%, rfl⟩
theorem leadsFirstBound : Bound "leads_first" leadsFirst := ⟨kernel_rfl%, rfl⟩
theorem otherNameBound : Bound "other_name" otherName := ⟨kernel_rfl%, rfl⟩
theorem namedFairnessBound : Bound "named_fairness" namedFairness := ⟨kernel_rfl%, rfl⟩
theorem staysBound : Bound "stays" stays := ⟨kernel_rfl%, rfl⟩
theorem initiallyBound : Bound "initial" initially := ⟨kernel_rfl%, rfl⟩
theorem stabilityBound : Bound "stability" stability := ⟨kernel_rfl%, rfl⟩
theorem connectedBound : Bound "connected" connected := ⟨kernel_rfl%, rfl⟩
theorem faultyElsewhereBound : Bound "faulty_elsewhere" faultyElsewhere := ⟨kernel_rfl%, rfl⟩
theorem refinesBound : Bound "refines" refines := ⟨kernel_rfl%, rfl⟩
theorem refinesFairBound : Bound "refines_fair" refinesFair := ⟨kernel_rfl%, rfl⟩
theorem pendingBound : Bound "pending" pending := ⟨kernel_rfl%, rfl⟩
theorem askedFairnessBound : Bound "asked_fairness" askedFairness := ⟨kernel_rfl%, rfl⟩
theorem missingFairnessBound : Bound "missing_fairness" missingFairness := ⟨kernel_rfl%, rfl⟩
theorem lateBound : Bound "late" late := ⟨kernel_rfl%, rfl⟩
theorem idleBound : Bound "idle" idle := ⟨kernel_rfl%, rfl⟩
theorem subcycleBound : Bound "subcycle" subcycle := ⟨kernel_rfl%, rfl⟩
theorem leadsLateBound : Bound "leads_late" leadsLate := ⟨kernel_rfl%, rfl⟩
theorem twiceBound : Bound "twice" twice := ⟨kernel_rfl%, rfl⟩
theorem trappedBound : Bound "trapped" trapped := ⟨kernel_rfl%, rfl⟩
theorem trappedInvariantBound : Bound "trapped_invariant" trappedInvariant := ⟨kernel_rfl%, rfl⟩
theorem trappedFailsBound : Bound "trapped_fails" trappedFails := ⟨kernel_rfl%, rfl⟩
theorem initialFailsBound : Bound "initial_fails" initialFails := ⟨kernel_rfl%, rfl⟩
theorem invariantFailsBound : Bound "invariant_fails" invariantFails := ⟨kernel_rfl%, rfl⟩
theorem recursBound : Bound "recurs" recurs := ⟨kernel_rfl%, rfl⟩
theorem inlineBound : Bound "inline" inline := ⟨kernel_rfl%, rfl⟩
theorem partlyBound : Bound "partly" partly := ⟨kernel_rfl%, rfl⟩
theorem faultyBound : Bound "faulty" faulty := ⟨kernel_rfl%, rfl⟩
theorem faultyFairnessBound : Bound "faulty_fairness" faultyFairness := ⟨kernel_rfl%, rfl⟩
theorem pendingFairnessBound : Bound "pending_fairness" pendingFairness := ⟨kernel_rfl%, rfl⟩
theorem pendingViewBound : Bound "pending_view" pendingView := ⟨kernel_rfl%, rfl⟩
theorem constrainedBound : Bound "constrained" constrained := ⟨kernel_rfl%, rfl⟩
theorem stepConstrainedBound : Bound "step_constrained" stepConstrained := ⟨kernel_rfl%, rfl⟩
theorem invariantFirstBound : Bound "invariant_first" invariantFirst := ⟨kernel_rfl%, rfl⟩
theorem stepFirstBound : Bound "step_first" stepFirst := ⟨kernel_rfl%, rfl⟩
theorem refinementFirstBound : Bound "refinement_first" refinementFirst := ⟨kernel_rfl%, rfl⟩
theorem unaskedBound : Bound "unasked" unasked := ⟨kernel_rfl%, rfl⟩
theorem reducedBound : BoundT swap "reduced" reduced.base.scope reduced := ⟨kernel_rfl%, rfl⟩

/-! ## Properties that hold -/

abbrev Held (m : String) (c : TemporalContext) (ks : List Occurrence) : Prop := SafeT subject m c.base.scope ks

/-- The states, the steps and the refinements by their tree, and then the property by its proof. -/
local macro "held% " bound:term:max p:term:max : term => `(closedT (all := three) (p := $p) $bound ⟨rfl, rfl⟩
  kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%
  (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%)

def arrivesProof : Proof := proof% "cases_arrives.cert.json" "3.0"

theorem arrives_holds : Held "arrives" arrives [⟨3, 0⟩] :=
  held% arrivesBound arrivesProof
theorem leads_holds : Held "leads" leads [⟨3, 0⟩] :=
  held% leadsBound (proof% "cases_leads.cert.json" "3.0")
theorem leads_first_holds : Held "leads_first" leadsFirst [⟨3, 0⟩] :=
  held% leadsFirstBound (proof% "cases_leads_first.cert.json" "3.0")
theorem other_name_holds : Held "other_name" otherName [⟨3, 0⟩] :=
  held% otherNameBound (proof% "cases_other_name.cert.json" "3.0")
theorem named_fairness_holds : Held "named_fairness" namedFairness [⟨3, 0⟩] :=
  held% namedFairnessBound (proof% "cases_named_fairness.cert.json" "3.0")
theorem stays_holds : Held "stays" stays [⟨3, 0⟩] :=
  held% staysBound (proof% "cases_stays.cert.json" "3.0")
theorem initial_holds : Held "initial" initially [⟨3, 0⟩] :=
  held% initiallyBound (proof% "cases_initial.cert.json" "3.0")
theorem stability_holds : Held "stability" stability [⟨3, 0⟩] :=
  held% stabilityBound (proof% "cases_stability.cert.json" "3.0")
theorem connected_holds : Held "connected" connected [⟨3, 0⟩] :=
  held% connectedBound (proof% "cases_connected.cert.json" "3.0")
theorem faulty_elsewhere_holds : Held "faulty_elsewhere" faultyElsewhere [⟨3, 0⟩] :=
  held% faultyElsewhereBound (proof% "cases_faulty_elsewhere.cert.json" "3.0")
theorem refines_holds : Held "refines" refines [⟨3, 0⟩] :=
  held% refinesBound (proof% "cases_refines.cert.json" "3.0")
theorem refines_fair_holds : Held "refines_fair" refinesFair [⟨3, 0⟩] :=
  held% refinesFairBound (proof% "cases_refines_fair.cert.json" "3.0")
theorem pending_holds : Held "pending" pending [⟨3, 3⟩] :=
  held% pendingBound (proof% "cases_pending.cert.json" "3.3")
theorem inline_after_fairness : Held "missing_fairness" missingFairness [⟨3, 1⟩] :=
  held% missingFairnessBound (proof% "cases_missing_fairness.cert.json" "3.1")

/-- Two properties are added one by one. -/
theorem inline_holds : Held "inline" inline [⟨3, 1⟩, ⟨3, 0⟩] :=
  holdsT (all := three) (p := proof% "cases_inline.cert.json" "3.1") inlineBound
    (held% inlineBound (proof% "cases_inline.cert.json" "3.0")) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%

/-- The parts of a conjunction, through a named formula and the Boolean operators. -/
theorem connected_parts : connected.standings = [(⟨3, 0⟩, .selected [.initial, .invariant, .live, .live])] ∧
    initially.standings = [(⟨3, 0⟩, .selected [.initial])] := by decide +kernel

/-- `finish_too` is no action of `next`, and the step of `finish` takes it: the names do not matter. -/
theorem other_name_takes : (otherName.fairness.clauses.map fun k =>
    (otherName.fairness.took k (at' 1) (at' 3), otherName.fairness.took k (at' 1) (at' 0))) =
      [(true, true), (true, false)] := by decide +kernel

/-- `stay` gives the present state everywhere. So it is enabled nowhere. -/
theorem stays_disabled : (stays.fairness.clauses.map fun k => three.every (stays.fairness.idle k)) =
    [false, false, true] := by decide +kernel

/-- Each needs the proof of its own model: with a weak condition for `finish` it is none. -/
theorem late_proofs : proves arrives ⟨3, 0⟩ three arrivesProof = true ∧
    proves late ⟨3, 0⟩ three arrivesProof = false ∧ proves arrives ⟨3, 1⟩ three arrivesProof = false := by
  decide +kernel

/-- A proof that claims an empty graph, one that gives up the whole component for one condition, one that lacks
a node, one with a missing arc and one without ways are none. -/
theorem forged_proofs :
    proves arrives ⟨3, 0⟩ three { arrivesProof with empty := .done } = false ∧
    proves arrives ⟨3, 0⟩ three { arrivesProof with empty := .strong 2 3 .done } = false ∧
    proves arrives ⟨3, 0⟩ three { arrivesProof with empty := .often 2 } = false ∧
    proves arrives ⟨3, 0⟩ three { arrivesProof with nodes := .node .leaf (at' 0) [([true], 1)] .leaf } = false ∧
    proves arrives ⟨3, 0⟩ three { arrivesProof with nodes := .leaf } = false ∧
    proves arrives ⟨3, 0⟩ three { arrivesProof with arcs := arrivesProof.arcs.drop 1 } = false ∧
    proves arrives ⟨3, 0⟩ three { arrivesProof with ways := .leaf } = false := by decide +kernel

/-! ### The same state by state -/

/-- What `judged_each` asks of a proof, whole. -/
def passed (c : TemporalContext) (k : Occurrence) (all : Tree) (p : Proof) : Bool :=
  match c.at_ k with
  | none => false
  | some j => all.every (c.goesOn p.ways) && all.every (c.passes j p.nodes p.empty false) &&
      (c.product j).begins p.nodes j.form.plain

theorem passed_sound {c : TemporalContext} {k all p} (reached : ∀ v, Reached c.base v → all.Mem v)
    (h : passed c k all p = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  unfold passed at h
  split at h
  · cases h
  · rename_i j at_
    simp only [Bool.and_eq_true] at h
    exact judged_each false at_ reached h.1.1 h.1.2 h.2

/-- `late_proofs` again: with a weak condition for `finish`, or of another property, it is no proof. -/
theorem late_passed : passed arrives ⟨3, 0⟩ three arrivesProof = true ∧
    passed late ⟨3, 0⟩ three arrivesProof = false ∧ passed arrives ⟨3, 1⟩ three arrivesProof = false := by
  decide +kernel

/-- An empty product misses the trigger at 1 if checked only at 0. A bare eventuality
cannot use the suffix rule even with an empty table. -/
theorem suffix_needs_later_states :
    (match leadsLate.at_ ⟨3, 0⟩ with
     | some j => leadsLate.startsFor j .leaf true &&
         leadsLate.passes j .leaf .done true (at' 0) &&
         !leadsLate.passes j .leaf .done true (at' 1)
     | none => false) = true ∧
    (match arrives.at_ ⟨3, 0⟩ with
     | some j => arrives.startsFor j .leaf true
     | none => true) = false := by decide +kernel

/-- `forged_proofs` again. Only the list of arcs is not read, because each arc is computed from its state. -/
theorem forged_passed :
    passed arrives ⟨3, 0⟩ three { arrivesProof with empty := .done } = false ∧
    passed arrives ⟨3, 0⟩ three { arrivesProof with empty := .strong 2 3 .done } = false ∧
    passed arrives ⟨3, 0⟩ three { arrivesProof with empty := .often 2 } = false ∧
    passed arrives ⟨3, 0⟩ three { arrivesProof with nodes := .node .leaf (at' 0) [([true], 1)] .leaf } = false ∧
    passed arrives ⟨3, 0⟩ three { arrivesProof with nodes := .leaf } = false ∧
    passed arrives ⟨3, 0⟩ three { arrivesProof with arcs := [] } = true ∧
    passed arrives ⟨3, 0⟩ three { arrivesProof with ways := .leaf } = false := by decide +kernel

/-! ## Properties that fail -/

/-- 0 and 1 forever. -/
def sway : Loop V := lasso [] 0 [1]
/-- 0 and 2 forever. -/
def aside : Loop V := lasso [] 0 [2]
/-- 0, 1, and then 3 forever. -/
def ends : Loop V := lasso [0, 1] 3 []

abbrev Fails (m : String) (c : TemporalContext) (k : Occurrence) (l : Loop V) : Prop :=
  ViolationT subject m c.base.scope k l

theorem late_fails : Fails "late" late ⟨3, 0⟩ sway := violationT lateBound kernel_rfl%
/-- Asking for fairness leaves the counterexample to the free function in place. -/
theorem asked_fairness_fails : Fails "asked_fairness" askedFairness ⟨3, 0⟩ sway :=
  violationT askedFairnessBound kernel_rfl%
theorem idle_fails : Fails "idle" idle ⟨2, 0⟩ (lasso [] 0 []) := violationT idleBound kernel_rfl%
theorem leads_late_fails : Fails "leads_late" leadsLate ⟨3, 0⟩ sway := violationT leadsLateBound kernel_rfl%
theorem subcycle_fails : Fails "subcycle" subcycle ⟨3, 0⟩ aside := violationT subcycleBound kernel_rfl%
theorem trapped_fails_fails : Fails "trapped_fails" trappedFails ⟨3, 0⟩ (lasso [] 0 []) :=
  violationT trappedFailsBound kernel_rfl%
theorem initial_fails_fails : Fails "initial_fails" initialFails ⟨3, 0⟩ ends :=
  violationT initialFailsBound kernel_rfl%
theorem invariant_fails_fails : Fails "invariant_fails" invariantFails ⟨3, 0⟩ ends :=
  violationT invariantFailsBound kernel_rfl%
theorem recurs_fails : Fails "recurs" recurs ⟨3, 0⟩ ends := violationT recursBound kernel_rfl%
theorem partly_fails : Fails "partly" partly ⟨3, 0⟩ ends := violationT partlyBound kernel_rfl%

theorem late_never_holds {scope ks} (mem : ⟨3, 0⟩ ∈ ks) : ¬ SafeT subject "late" scope ks :=
  fun h => exclusiveT h mem late_fails

theorem arrives_never_fails {scope l} : ¬ ViolationT subject "arrives" scope ⟨3, 0⟩ l :=
  exclusiveT arrives_holds (by simp)

/-- The loop is no fair behavior once the clause for `finish` is strong. So a claim cannot drop or weaken it. -/
theorem sway_unfair : brokenT late ⟨3, 0⟩ sway = true ∧ brokenT arrives ⟨3, 0⟩ sway = false ∧
    (arrives.fairness.clauses.map (arrives.fairness.kept sway)) = [true, false] ∧
    (late.fairness.clauses.map (late.fairness.kept sway)) = [true, true] := by decide +kernel

/-- The loop 0, 1, 0, 2 goes through the whole component and breaks the strong clause. 0 and 2 alone keep it. -/
theorem subcycle_whole : brokenT subcycle ⟨3, 0⟩ (lasso [] 0 [1, 0, 2]) = false ∧
    brokenT subcycle ⟨3, 0⟩ aside = true ∧ brokenT subcycle ⟨3, 0⟩ (lasso [0, 1] 0 [2]) = true := by decide +kernel

/-- What is not the behavior: a stutter that the weak clause forbids, a loop whose closing step is none of the
model, one that skips a state, one that starts elsewhere, and one that satisfies the property. -/
theorem late_forged : brokenT late ⟨3, 0⟩ (lasso [] 0 []) = false ∧
    brokenT late ⟨3, 0⟩ (lasso [] 0 [1, 3]) = false ∧ brokenT late ⟨3, 0⟩ (lasso [] 0 [2]) = false ∧
    brokenT late ⟨3, 0⟩ (lasso [] 1 [0]) = false ∧ brokenT late ⟨3, 0⟩ ends = false := by decide +kernel

/-- Nor is it one of another property, another setting or another place in the list. -/
theorem late_elsewhere : brokenT late ⟨3, 1⟩ sway = false ∧ brokenT late ⟨2, 0⟩ sway = false ∧
    brokenT twice ⟨3, 0⟩ sway = false ∧ brokenT twice ⟨3, 1⟩ sway = true ∧ brokenT twice ⟨3, 2⟩ sway = false ∧
    brokenT twice ⟨3, 2⟩ ends = true := by decide +kernel

/-- The place that a trace goes back to is counted from 0, and one outside of it is none. -/
theorem endings : Loop.of [at' 0, at' 1] (.back 0) = some sway ∧
    Loop.of [at' 0, at' 1] (.back 1) = some (lasso [0] 1 []) ∧ Loop.of [at' 0, at' 1] (.back 2) = none ∧
    Loop.of [at' 0, at' 1] .stutters = some (lasso [0] 1 []) ∧ Loop.of ([] : List V) .stutters = none ∧
    Loop.of ([] : List V) (.back 0) = none ∧ brokenT late ⟨3, 0⟩ (lasso [0] 1 []) = false := by decide +kernel

/-! ## Fairness that rules out a state -/

def trappedProof : Proof := stuckProof% "cases_trapped.cert.json"

theorem trapped_reached : Reached trapped.base (at' 1) :=
  witnessed_sound (xs := [(at' 1, some (at' 0)), (at' 0, none)]) kernel_rfl% _ List.mem_cons_self

/-- `jump` is enabled at 1, and `next` has no such step. -/
theorem trapped_jump : trapped.fairness.clauses.map (trapped.fairness.changes · (at' 1)) = [.ok [at' 9]] ∧
    trapped.base.edges (at' 1) = [] := by decide +kernel

theorem trapped_stops : ¬ trapped.Continues (at' 1) := stops_sound (p := trappedProof) kernel_rfl%

/-- A fair behavior goes on from 0. One is not enough. -/
theorem trapped_start : trapped.Continues (at' 0) :=
  ⟨(lasso [] 0 []).run, rfl, TemporalContext.fairly_sound (l := lasso [] 0 []) kernel_rfl%⟩

theorem trapped_open : ∀ j, ¬ trapped.Holds j := TemporalContext.unclosed trapped_reached trapped_stops

/-- An invariant is no exception, and the engine does not ask for that. The older claim still has it. -/
theorem trapped_invariant_open : ∀ j, ¬ trappedInvariant.Holds j :=
  TemporalContext.unclosed (v := at' 1)
    (witnessed_sound (xs := [(at' 1, some (at' 0)), (at' 0, none)]) kernel_rfl% _ List.mem_cons_self)
    (stops_sound (p := trappedProof) kernel_rfl%)

/-- The behavior that stays at 0 breaks a property all the same. -/
theorem trapped_stands : ¬ trappedFails.Continues (at' 1) ∧
    Fails "trapped_fails" trappedFails ⟨3, 0⟩ (lasso [] 0 []) :=
  ⟨stops_sound (p := trappedProof) kernel_rfl%, trapped_fails_fails⟩

/-- Ways that lead to no fair loop, or round in a circle, are none. -/
theorem forged_ways :
    closes trapped two (.node .leaf (at' 0) (.loop (lasso [] 0 [])) .leaf) = false ∧
    closes trapped two (.node (.node .leaf (at' 0) (.loop (lasso [] 0 [])) .leaf) (at' 1)
      (.loop (lasso [] 1 [])) .leaf) = false ∧
    closes arrives three (.node (.node .leaf (at' 0) (.step 1 (at' 1)) .leaf) (at' 1) (.step 1 (at' 0))
      (.node .leaf (at' 3) (.loop (lasso [] 3 [])) .leaf)) = false ∧
    closes arrives three (.node (.node .leaf (at' 0) (.step 2 (at' 1)) .leaf) (at' 1) (.step 1 (at' 3))
      (.node .leaf (at' 3) (.loop (lasso [] 3 [])) .leaf)) = true := by decide +kernel

/-! ## Faults -/

theorem reached_one {c : TemporalContext} (h : witnessed c.base [(at' 1, some (at' 0)), (at' 0, none)] = true) :
    Reached c.base (at' 1) := witnessed_sound h _ List.mem_cons_self

/-- The predicate divides by zero at 1. It is not false there, so the property neither holds nor fails. -/
theorem faulty_open : ∀ j ∈ faulty.judged, ¬ faulty.Holds j ∧ faulty.answered j (at' 1) = false ∧
    faulty.answered j (at' 0) = true := by
  have bad : (faulty.judged.all fun j => !faulty.answered j (at' 1) && faulty.answered j (at' 0)) = true := kernel_rfl%
  intro j hj
  have := List.all_eq_true.mp bad j hj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  refine ⟨TemporalContext.unanswered (reached_one kernel_rfl%) fun yes => ?_, this⟩
  rw [TemporalContext.answered_iff.mpr yes] at this
  cases this.1

/-- The same of an action, although one of its branches is a step. -/
theorem faulty_fairness_open : ∀ j ∈ faultyFairness.judged, ¬ faultyFairness.Holds j := by
  have bad : (faultyFairness.judged.all fun j => !faultyFairness.answered j (at' 1)) = true := kernel_rfl%
  intro j hj
  refine TemporalContext.unanswered (reached_one kernel_rfl%) fun yes => ?_
  have := List.all_eq_true.mp bad j hj
  rw [TemporalContext.answered_iff.mpr yes] at this
  cases this

theorem faulty_lassos : brokenT faulty ⟨3, 0⟩ sway = false ∧ brokenT faulty ⟨3, 0⟩ ends = false ∧
    brokenT faultyFairness ⟨3, 0⟩ sway = false ∧ brokenT faultyFairness ⟨3, 0⟩ ends = false := by decide +kernel

/-! ## What stays open -/

/-- What becomes of each property, without the place of a gap. -/
def fate (c : TemporalContext) : List (Occurrence × String) := c.standings.map fun (k, a) => (k, match a with
  | .selected _ => "selected"
  | .constrained => "constrained"
  | .reduced => "reduced"
  | .unfair _ => "unfair"
  | .unsupported _ => "unsupported")

/-- A predicate of a step, in place or by its name, and a binder stay open. The one after them is judged. -/
theorem pending_fate : fate pending = [(⟨3, 0⟩, "unsupported"), (⟨3, 1⟩, "unsupported"), (⟨3, 2⟩, "unsupported"),
    (⟨3, 3⟩, "selected")] := kernel_rfl%

/-- A binder of a fairness and a view leave every property open. -/
theorem fairness_fate : fate pendingFairness = [(⟨3, 0⟩, "unfair")] ∧ fate pendingView = [(⟨3, 0⟩, "unfair")] :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem model_fate : fate constrained = [(⟨3, 0⟩, "constrained")] ∧
    fate stepConstrained = [(⟨3, 0⟩, "constrained")] ∧ fate reduced = [(⟨4, 0⟩, "reduced")] ∧ fate unasked = [] :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- An open property has no verdict of either kind, under any scope. -/
theorem pending_silent : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeT subject "pending" scope ks) ∧
    ∀ scope l, ¬ ViolationT subject "pending" scope ⟨3, 0⟩ l := unjudged pendingBound.1 (by decide +kernel)

theorem constrained_silent : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeT subject "constrained" scope ks) ∧
    ∀ scope l, ¬ ViolationT subject "constrained" scope ⟨3, 0⟩ l := unjudged constrainedBound.1 (by decide +kernel)

theorem view_silent : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeT subject "pending_view" scope ks) ∧
    ∀ scope l, ¬ ViolationT subject "pending_view" scope ⟨3, 0⟩ l := unjudged pendingViewBound.1 (by decide +kernel)

/-! ## Failures of a state, a step or a refinement -/

/-- The state 3 breaks the invariant, and the lasso does not go there. Both are true of the model. -/
theorem invariant_first_both : Fails "invariant_first" invariantFirst ⟨3, 0⟩ sway ∧
    (∀ scope ks, ¬ SafeT subject "invariant_first" scope ks) := by
  refine ⟨violationT invariantFirstBound kernel_rfl%, fun scope ks h => ?_⟩
  exact exclusiveC (safeC_of_safeS (safeS_of_safeR (safeR_of_safeT h)))
    (violationC (tr := [at' 3, at' 1, at' 0]) (f := .predicateFalse 0)
      (boundC_of_boundS (boundS_of_boundR (boundR_of_boundT invariantFirstBound))) kernel_rfl%)

/-- A lasso with a step that breaks a step property or a refinement is no witness: that failure comes first. -/
theorem steps_first : brokenT stepFirst ⟨3, 0⟩ sway = false ∧ brokenT refinementFirst ⟨3, 0⟩ sway = false := by
  decide +kernel

/-! ## Claims -/

theorem arrives_claim : Claim subject "arrives" .Full [] none [] [] [(⟨3, 0⟩, .selected [.live])] (.holds [⟨3, 0⟩]) :=
  (kernel_rfl% : pendingOf subject "arrives" (.holds [⟨3, 0⟩]) = []) ▸
    claim (coverage := arrives.base.scope) kernel_rfl% arrives_holds

/-- The same model by its states alone keeps both settings, and is not `Full`. -/
theorem arrives_states : describes subject "arrives" (.Projected ("fairness", 2) [("properties", 3)]) [] none []
      [(⟨3, 0⟩, .selected [.live])] arrives.base.scope (.states .safe) = true ∧
    describes subject "arrives" .Full [] none [] [(⟨3, 0⟩, .selected [.live])] arrives.base.scope
      (.states .safe) = false := by decide +kernel

/-- What a claim of `twice` says of its three properties. -/
def three_ : List (Occurrence × AskedT) :=
  [(⟨3, 0⟩, .selected [.invariant]), (⟨3, 1⟩, .selected [.live]), (⟨3, 2⟩, .selected [.invariant])]

/-- One that fails leaves the others open, and one that holds does too. Both settings stay. -/
theorem twice_claims :
    describes subject "twice" (.Projected ("fairness", 2) [("properties", 3)]) [] none [] three_ twice.base.scope
      (.refuted ⟨3, 1⟩ sway) = true ∧
    describes subject "twice" .Full [] none [] three_ twice.base.scope (.refuted ⟨3, 1⟩ sway) = false ∧
    describes subject "twice" (.Projected ("fairness", 2) [("properties", 3)]) [] none [] three_ twice.base.scope
      (.holds [⟨3, 0⟩]) = true ∧
    describes subject "twice" .Full [] none [] three_ twice.base.scope (.holds [⟨3, 0⟩]) = false ∧
    describes subject "twice" (.Projected ("fairness", 2) [("properties", 3)]) [] none [] (three_.drop 1)
      twice.base.scope (.holds [⟨3, 0⟩]) = false := by decide +kernel

theorem pending_claim : Claim subject "pending" (.Projected ("fairness", 2) [("properties", 3)]) [] none []
    (pendingOf subject "pending" (.holds [⟨3, 3⟩])) pending.standings (.holds [⟨3, 3⟩]) :=
  claim (coverage := pending.base.scope) kernel_rfl% pending_holds

/-- The engine refutes the first property. The claim about the second one must leave it open. -/
theorem fairness_requested : Claim subject "missing_fairness" (.Projected ("fairness", 2) [("properties", 3)]) []
    none [] (pendingOf subject "missing_fairness" (.holds [⟨3, 1⟩])) missingFairness.standings (.holds [⟨3, 1⟩]) :=
  claim (coverage := missingFairness.base.scope) kernel_rfl% inline_after_fairness

theorem fairness_unjudged : (∀ scope ks, ⟨3, 0⟩ ∈ ks → ¬ SafeT subject "missing_fairness" scope ks) ∧
    ∀ scope l, ¬ ViolationT subject "missing_fairness" scope ⟨3, 0⟩ l :=
  unjudged missingFairnessBound.1 (by decide +kernel)

/-- A refinement that asks for fairness keeps the fairness open, and one that does not leaves nothing open. -/
theorem refines_claims :
    describes subject "refines" .Full [] none [(⟨5, 0⟩, .selected)] [(⟨3, 0⟩, .selected [.live])]
      refines.base.scope (.holds [⟨3, 0⟩]) = true ∧
    describes subject "refines_fair" (.Projected ("fairness", 2) [("refines", 5)]) [] none [(⟨5, 0⟩, .fair)]
      [(⟨3, 0⟩, .selected [.live])] refinesFair.base.scope (.holds [⟨3, 0⟩]) = true ∧
    describes subject "refines_fair" (.Projected ("refines", 5) []) [] none [(⟨5, 0⟩, .fair)]
      [(⟨3, 0⟩, .selected [.live])] refinesFair.base.scope (.holds [⟨3, 0⟩]) = false := by decide +kernel

/-- Fairness without a property stays an omission. -/
theorem unasked_claim : describes subject "unasked" (.Projected ("fairness", 2) []) [] none [] []
      unasked.base.scope (.states .safe) = true ∧
    describes subject "unasked" .Full [] none [] [] unasked.base.scope (.holds []) = false := by decide +kernel

theorem late_claims {scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' hs}
    (a : Claim subject "late" scope ks ps rs pending asked (.refuted ⟨3, 0⟩ sway)) (mem : ⟨3, 0⟩ ∈ hs) :
    ¬ Claim subject "late" scope' ks' ps' rs' pending' asked' (.holds hs) := fun h => claim_exclusive h mem a

end F0.V11.TemporalControls
