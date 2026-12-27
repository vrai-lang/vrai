import V11Cert
import V11Refuse
import CanonicalQuote
import SourceStatementV11

/-!
# Ways a constraint, a terminal state, an omission or a witness could hide a failure

Each is refuted for a model of `controls/constrained.spock`, `nat.spock`, `terminal.spock`,
`omitted.spock`, `linked.spock` or `driven.spock`, through the reader that the corpus uses, and step
constraints for models of `stepped.spock`. A few more predicates of that file are put in force through the loader alone.
`controls.py` compiles this beside the exported graphs.
-/

namespace F0.V11.Controls
open SourceStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "constrained.json"
def natural : Surface.Graph := inputGraph% "nat.json"

def ending : Surface.Graph := inputGraph% "terminal.json"
def omitting : Surface.Graph := inputGraph% "omitted.json"

def at' (x : Int) : V := .con 0 [.int x]

def good : Context := ⟨program% "constrained.json" "good", filters% "constrained.json" "good"⟩
def cutOff : Context := ⟨program% "constrained.json" "cut_off", filters% "constrained.json" "cut_off"⟩
def unsatisfiable : Context :=
  ⟨program% "constrained.json" "unsatisfiable", filters% "constrained.json" "unsatisfiable"⟩
def hiddenStart : Context :=
  ⟨program% "constrained.json" "hidden_start", filters% "constrained.json" "hidden_start"⟩
def hiddenSuccessor : Context :=
  ⟨program% "constrained.json" "hidden_successor", filters% "constrained.json" "hidden_successor"⟩
def maskedDeadlock : Context :=
  ⟨program% "constrained.json" "masked_deadlock", filters% "constrained.json" "masked_deadlock"⟩
def orderFault : Context :=
  ⟨program% "constrained.json" "order_fault", filters% "constrained.json" "order_fault"⟩
def orderStop : Context :=
  ⟨program% "constrained.json" "order_stop", filters% "constrained.json" "order_stop"⟩
def lateFault : Context :=
  ⟨program% "constrained.json" "late_fault", filters% "constrained.json" "late_fault"⟩
def natConstraint : Context :=
  ⟨program% "nat.json" "constraint_nat", filters% "nat.json" "constraint_nat"⟩

theorem goodBound : BoundC subject "good" .full good := ⟨kernel_rfl%, kernel_rfl%⟩
theorem cutOffBound : BoundC subject "cut_off" .full cutOff := ⟨kernel_rfl%, kernel_rfl%⟩
theorem unsatisfiableBound : BoundC subject "unsatisfiable" .full unsatisfiable :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem hiddenStartBound : BoundC subject "hidden_start" .full hiddenStart :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem hiddenSuccessorBound : BoundC subject "hidden_successor" .full hiddenSuccessor :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem maskedDeadlockBound : BoundC subject "masked_deadlock" .full maskedDeadlock :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem orderFaultBound : BoundC subject "order_fault" .full orderFault :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem orderStopBound : BoundC subject "order_stop" .full orderStop := ⟨kernel_rfl%, kernel_rfl%⟩
theorem lateFaultBound : BoundC subject "late_fault" .full lateFault := ⟨kernel_rfl%, kernel_rfl%⟩
theorem natConstraintBound : BoundC natural "constraint_nat" .full natConstraint :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Positive -/

def three : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1) (.node .leaf (at' 2) .leaf)

theorem good_safe : SafeC subject "good" .full :=
  safeC goodBound (all := three) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- Every successor of the last state is excluded. That is not a deadlock. -/
theorem cut_off_safe : SafeC subject "cut_off" .full :=
  safeC cutOffBound (all := three) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- A set is met in the engine's order, so the division by zero is never reached. -/
theorem order_stop_safe : SafeC subject "order_stop" .full :=
  safeC orderStopBound (all := three) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

theorem late_fault_safe : SafeC subject "late_fault" .full :=
  safeC lateFaultBound (all := three) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-! ## A constraint hides nothing -/

theorem unsatisfiable_silent : Silent subject "unsatisfiable" :=
  silent_of_stuck unsatisfiableBound.1 kernel_rfl%

theorem hidden_start_no_safe : ¬ SafeC subject "hidden_start" .full := by
  rw [safeC_iff hiddenStartBound]
  exact hidden_start (v := at' 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The bad start is excluded, so no admitted trace shows it either. -/
theorem hidden_start_no_trace {f} : ¬ ViolationC subject "hidden_start" .full [at' 9] f := by
  rintro ⟨c, b, _, ok⟩
  cases Except.ok.inj (b.1.symm.trans hiddenStartBound.1)
  exact absurd ok (by decide +kernel)

theorem hidden_successor_no_safe : ¬ SafeC subject "hidden_successor" .full := by
  rw [safeC_iff hiddenSuccessorBound]
  exact hidden_step (v := at' 0) (w := at' 9) (by decide +kernel)
    (.start (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem masked_deadlock_found :
    ViolationC subject "masked_deadlock" .full [at' 2, at' 1, at' 0] .deadlock :=
  violationC maskedDeadlockBound kernel_rfl%

theorem masked_deadlock_no_safe : ¬ SafeC subject "masked_deadlock" .full :=
  fun s => exclusiveC s masked_deadlock_found

/-- A lexicographic order of sets would call this model safe. -/
theorem order_fault_found :
    ViolationC subject "order_fault" .full [at' 0] (.predicateFault 0) :=
  violationC orderFaultBound kernel_rfl%

theorem order_fault_no_safe : ¬ SafeC subject "order_fault" .full :=
  fun s => exclusiveC s order_fault_found

/-- The only start is clean. The constraint faults on it, which neither admits nor excludes it. -/
theorem constraint_fault_silent : Silent natural "constraint_nat" ∧
    natConstraint.base.starts.map natConstraint.base.diagnostic = [.ok none] :=
  ⟨silent_of_stuck natConstraintBound.1 kernel_rfl%, by decide +kernel⟩

/-! ## Altered or borrowed evidence -/

def whole (c : Context) (t : Tree) : Bool := startsC c t && t.every (goodC c t)

theorem intact : whole good three = true := kernel_rfl%

theorem altered :
    whole good .leaf = false ∧
    whole good (.node .leaf (at' 0) .leaf) = false ∧
    whole good (.node (.node .leaf (at' 0) .leaf) (at' 1) .leaf) = false ∧
    whole good (.node .leaf (at' 1) (.node .leaf (at' 2) .leaf)) = false ∧
    whole good (.node three (at' 7) .leaf) = false ∧
    whole { good with constraints := [] } three = false ∧
    whole { good with constraints := unsatisfiable.constraints } three = false := by decide +kernel

theorem borrowed :
    whole unsatisfiable three = false ∧ whole hiddenStart three = false ∧
    whole hiddenSuccessor (.node .leaf (at' 0) .leaf) = false ∧
    whole maskedDeadlock three = false ∧ whole orderFault three = false ∧
    brokenC hiddenStart [at' 9] (.predicateFalse 0) = false ∧
    brokenC hiddenSuccessor [at' 9, at' 0] (.predicateFalse 0) = false ∧
    brokenC good [at' 2, at' 1, at' 0] .deadlock = false ∧
    brokenC cutOff [at' 2, at' 1, at' 0] .deadlock = false := by decide +kernel

/-! ## A step constraint judges the step, not the state it leads to -/

open Lean Elab Term in
/-- Loads a model of `stepped.json` with the predicates named after it, `step:` before each that
judges a step. The position of each is its place in the list. -/
elab "under% " model:str names:str* : term => do
  let .ok (plan, _) := prepare (← graphFile "stepped.json") model.getString | throwError "plan"
  let sources : List Filter := names.toList.zipIdx.map fun (n, i) =>
    match n.getString.splitOn "step:" with
    | ["", x] => ⟨.step, i, x⟩
    | _ => ⟨.state, i, n.getString⟩
  let .ok (p, is) := loadWith plan model.getString (sources.map fun f => (f.kind, f.name))
    | throwError "load"
  let some ks := attach sources is | throwError "attach"
  return toExpr (⟨p, ks⟩ : Context)

def stepped : Surface.Graph := inputGraph% "stepped.json"

def loaded (model : String) (extra : List (FilterKind × String)) : Load (Program × List Nat) :=
  match prepare stepped model with
  | .ok (plan, _) => loadWith plan model extra
  | .error e => .gap (.frame e)

def rises : Context := under% "fan" "step:rises"
def notFromTwo : Context := under% "fan" "step:not_from_two"
def faulting : Context := under% "fan" "step:faults_from_three"
def neverFour : Context := under% "fan_bad" "step:never_four"
def stateFirst : Context := under% "fan" "step:faults_from_three" "below_four"
def mixed : Context := under% "fan" "step:rises" "small" "step:not_from_two" "small"

def five : Tree := .node (.node (.node .leaf (at' 0) .leaf) (at' 1) .leaf) (at' 2)
  (.node (.node .leaf (at' 3) .leaf) (at' 4) .leaf)
def uptoThree : Tree := .node (.node .leaf (at' 0) .leaf) (at' 1)
  (.node (.node .leaf (at' 2) .leaf) (at' 3) .leaf)

/-- The literals above are what the loader gives. -/
theorem steps_loaded :
    loaded "fan" [(.step, "rises")] = .ok (rises.base, rises.constraints.map (·.pred)) ∧
    loaded "fan" [(.step, "faults_from_three"), (.state, "below_four")] =
      .ok (stateFirst.base, stateFirst.constraints.map (·.pred)) ∧
    loaded "fan" [(.step, "rises"), (.state, "small"), (.step, "not_from_two"), (.state, "small")] =
      .ok (mixed.base, mixed.constraints.map (·.pred)) :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def signature (kind : FilterKind) (name why : String) : Bool :=
  match loaded "fan" [(kind, name)] with
  | .gap (.frame w) | .gap (.name w) => w == why
  | _ => false

/-- A step constraint is `fn(self, State) -> Bool` and nothing else, and a state constraint takes
no second state. -/
theorem step_signature :
    ["small", "level", "above", "between", "lent"].all
      (signature .step · "step predicate signature") = true ∧
    signature .step "pair" "step predicate signature" = true ∧
    signature .step "jump" "jump" = true ∧ signature .step "none" "none" = true ∧
    signature .state "rises" "predicate signature" = true := by decide +kernel

theorem steps_safe : rises.Safe :=
  closedC (all := five) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- 4 is in the set because the step from 1 is let through. The one from 2 is not, and it hides
nothing. -/
theorem excluded_step_safe : notFromTwo.Safe :=
  closedC (all := five) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

theorem three_ways :
    notFromTwo.lets (some (at' 1)) (at' 4) = .ok true ∧
    notFromTwo.lets (some (at' 2)) (at' 4) = .ok false ∧
    faulting.lets (some (at' 3)) (at' 4) = .fault := by decide +kernel

/-- 4 is in the set, admitted from 1 and from 2. The constraint still faults on the step from 3. -/
theorem fault_not_hidden : ¬ faulting.Safe :=
  unjudged_step (v := at' 3) (w := at' 4) (by decide +kernel)
    (.step (.start (v := at' 0) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel))
    (by decide +kernel) (by rw [show faulting.lets (some (at' 3)) (at' 4) = .fault by decide +kernel]; nofun)

theorem fault_refused :
    five.has (at' 4) = true ∧ whole faulting five = false ∧ goodC faulting five (at' 1) = true ∧
    goodC faulting five (at' 3) = false := by decide +kernel

/-- An excluded step to a state that breaks an invariant is no counterexample, and not safe. -/
theorem excluded_bad_step : ¬ neverFour.Safe ∧ whole neverFour uptoThree = false ∧
    whole neverFour five = false ∧
    brokenC neverFour [at' 4, at' 1, at' 0] (.predicateFalse 0) = false ∧
    broken neverFour.base [at' 4, at' 1, at' 0] (.predicateFalse 0) = true := by
  refine ⟨hidden_step (v := at' 1) (w := at' 4) (by decide +kernel)
    (.step (.start (v := at' 0) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel

/-- The state constraint excludes 4, so the division by zero is never reached. -/
theorem state_before_step :
    stateFirst.lets (some (at' 3)) (at' 4) = .ok false ∧ whole stateFirst uptoThree = true := by
  decide +kernel

/-- A trace needs every one of its steps, and a start is no step. -/
theorem trace_steps :
    notFromTwo.passes [at' 4, at' 1, at' 0] = true ∧
    notFromTwo.passes [at' 4, at' 2, at' 0] = false ∧
    faulting.passes [at' 4, at' 3, at' 0] = false ∧ neverFour.passes [at' 4] = true ∧
    neverFour.passes [] = false := by decide +kernel

/-- Neither the order of the settings, nor the kind of one, nor a repeated one is lost. -/
theorem order_kept :
    mixed.constraints.map (·.source.setting) =
      [("step_constraints", 0), ("constraints", 1), ("step_constraints", 2), ("constraints", 3)] ∧
    mixed.filters.map (·.source.setting) = [("constraints", 1), ("constraints", 3)] ∧
    mixed.steps.map (·.source.setting) = [("step_constraints", 0), ("step_constraints", 2)] := by
  decide +kernel

/-! The same through the setting. -/

def both : Context := ⟨program% "stepped.json" "both", filters% "stepped.json" "both"⟩
def bothTurned : Context := ⟨program% "stepped.json" "both_turned", filters% "stepped.json" "both_turned"⟩
def falling : Context := ⟨program% "stepped.json" "falling", filters% "stepped.json" "falling"⟩
def hides : Context := ⟨program% "stepped.json" "hides", filters% "stepped.json" "hides"⟩
def misjudged : Context := ⟨program% "stepped.json" "faulting", filters% "stepped.json" "faulting"⟩
def stutters : Context := ⟨program% "stepped.json" "stutters", filters% "stepped.json" "stutters"⟩
def stuck : Context := ⟨program% "stepped.json" "stuck", filters% "stepped.json" "stuck"⟩

theorem stepsBound : BoundC stepped "both" .full both ∧ BoundC stepped "both_turned" .full bothTurned ∧
    BoundC stepped "falling" .full falling ∧ BoundC stepped "hides" .full hides ∧
    BoundC stepped "faulting" .full misjudged ∧ BoundC stepped "stutters" .full stutters ∧
    BoundC stepped "stuck" .full stuck :=
  ⟨⟨kernel_rfl%, kernel_rfl%⟩, ⟨kernel_rfl%, kernel_rfl%⟩, ⟨kernel_rfl%, kernel_rfl%⟩,
   ⟨kernel_rfl%, kernel_rfl%⟩, ⟨kernel_rfl%, kernel_rfl%⟩, ⟨kernel_rfl%, kernel_rfl%⟩,
   ⟨kernel_rfl%, kernel_rfl%⟩⟩

/-- Two settings in either order. Every entry keeps its setting, its position, its place in the list
and its repetitions, and the claim names them all. -/
theorem both_claim : Claim stepped "both" .Full
    [("constraints", 2), ("constraints", 2), ("constraints", 2),
     ("step_constraints", 4), ("step_constraints", 4), ("step_constraints", 4)]
    (pendingOf stepped "both") .safe :=
  claim (coverage := .full) kernel_rfl%
    (safeC stepsBound.1 (all := uptoThree) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))

theorem both_turned_claim : Claim stepped "both_turned" .Full
    [("step_constraints", 0), ("step_constraints", 0), ("constraints", 4)]
    (pendingOf stepped "both_turned") .safe :=
  claim (coverage := .full) kernel_rfl%
    (safeC stepsBound.2.1 (all := uptoThree) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))

theorem names_kept :
    both.constraints.map (·.source.name) =
      ["small", "below_four", "small", "faults_from_three", "rises", "rises"] ∧
    bothTurned.constraints.map (·.source.name) = ["rises", "faults_from_three", "below_four"] := by
  decide +kernel

/-- No claim can leave out one of the two settings, or one of two equal entries. -/
theorem step_named {scope pending out} :
    ¬ Claim stepped "both_turned" scope [("constraints", 4)] pending out ∧
    ¬ Claim stepped "both_turned" scope [("step_constraints", 0), ("constraints", 4)] pending out ∧
    ¬ Claim stepped "both_turned" scope
      [("constraints", 4), ("step_constraints", 0), ("step_constraints", 0)] pending out := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have := (claim_constraints h both_turned_claim).2.1
      simp at this

/-- The source comes first and the target second. Swapped, every state would be reached. -/
theorem falling_stops : SafeC stepped "falling" .full ∧ falling.lets (some (at' 0)) (at' 1) = .ok false ∧
    falling.lets (some (at' 1)) (at' 0) = .ok true :=
  ⟨safeC stepsBound.2.2.1 (all := .node .leaf (at' 0) .leaf) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%), by decide +kernel, by decide +kernel⟩

theorem hides_no_safe : ¬ SafeC stepped "hides" .full := by
  rw [safeC_iff stepsBound.2.2.2.1]
  exact hidden_step (v := at' 1) (w := at' 4) (by decide +kernel)
    (.step (.start (v := at' 0) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The bad state is reached by steps that are excluded, so no trace shows it. -/
theorem hides_no_trace {f} : ¬ ViolationC stepped "hides" .full [at' 4, at' 1, at' 0] f := by
  rintro ⟨c, b, _, ok⟩
  cases Except.ok.inj (b.1.symm.trans stepsBound.2.2.2.1.1)
  exact absurd ok (by decide +kernel)

/-- 4 is reached twice by admitted steps. The third step faults. -/
theorem faults_no_safe : ¬ SafeC stepped "faulting" .full := by
  rw [safeC_iff stepsBound.2.2.2.2.1]
  exact unjudged_step (v := at' 3) (w := at' 4) (by decide +kernel)
    (.step (.start (v := at' 0) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel))
    (by decide +kernel) (by rw [show misjudged.lets (some (at' 3)) (at' 4) = .fault by decide +kernel]; nofun)

/-- The engine skips a step from a state to itself, and calls this model safe. Here it is judged. -/
theorem stutters_no_safe : ¬ SafeC stepped "stutters" .full := by
  rw [safeC_iff stepsBound.2.2.2.2.2.1]
  exact unjudged_step (v := at' 4) (w := at' 4) (by decide +kernel)
    (.step (.step (.start (v := at' 0) (by decide +kernel) (by decide +kernel)) (w := at' 1)
      (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by rw [show stutters.lets (some (at' 4)) (at' 4) = .fault by decide +kernel]; nofun)

/-- A state without successors is a deadlock, whatever the step constraints say. -/
theorem stuck_found : ViolationC stepped "stuck" .full [at' 1, at' 0] .deadlock :=
  violationC stepsBound.2.2.2.2.2.2 kernel_rfl%

/-! ## The fallback linker -/

def linking : Surface.Graph := inputGraph% "linked.json"

/-- The same files with every declaration in the opposite order. -/
def turned : Surface.Graph :=
  { linking with files := linking.files.map fun f => { f with ast := ⟨f.ast.items.reverse⟩ },
                 models := linking.models.reverse }

/-- `parts.spock` imports itself. -/
def looped : Surface.Graph :=
  { linking with files := linking.files.map fun f =>
    if f.path == linking.entry then f else { f with ast := ⟨f.ast.items ++
      linking.files.flatMap (·.ast.items.filter fun
        | .use u => (u.imports matches .path)
        | _ => false)⟩ } }

def linkError (g : Surface.Graph) (m : String) : Option String :=
  match Link.link g m with | .ok _ => none | .error e => some e

/-- The step of the linked model, and the file and step of each refinement target. -/
def steps (g : Surface.Graph) (m : String) : Option (List String × List (List String)) := do
  let next := fun (es : List Surface.ModelEntry) => es.flatMap fun
    | .set k (.mk (.path p) _) _ => if k.text == "next" then p.segments.map (·.text) else []
    | _ => []
  let (plan, _) ← (prepare g m).toOption
  let .ok (_, items) := SourceSem.entryItems plan.canonical | none
  let .ok model := SourceSem.selectModel m items | none
  return (next model.entries, plan.pending.map (next ·.target.entries))

/-- The pinned linker does not decide these, so the theorems below are about the fallback. -/
theorem only_fallback : ["live", "before", "calm", "theirs", "filled"].all (fun m =>
    (Frontend.Integrated.modules linking m).toOption.isNone && (linkError linking m).isNone) = true := kernel_rfl%

/-- A model and a refinement take the spec of a name, never the model, whichever comes first. -/
theorem spec_not_model :
    steps linking "live" = some (["State", "turn"], [["controls/parts.spock#State", "next"]]) ∧
    steps linking "before" = some (["State", "turn"], []) ∧
    steps linking "calm" = some (["State", "next"], []) ∧
    steps linking "theirs" = some (["controls/parts.spock#State", "never"], []) :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem order_free :
    ["live", "before", "calm", "theirs", "filled"].map (steps turned) =
      ["live", "before", "calm", "theirs", "filled"].map (steps linking) := kernel_rfl%

theorem links_refused :
    linkError looped "live" = some "modules: cyclic import" ∧
    linkError { linking with models := ["live"] } "live" = some "modules: model index" ∧
    linkError linking "loud" = some "modules: unknown model" ∧
    linkError { linking with files := linking.files.take 1 } "live" = some "modules: unresolved import" :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A refinement whose target the linker did not keep is refused, never dropped. -/
theorem target_lost : (match canonical linking "live" with
    | .ok (.fallback r, flat, items, es) =>
      match planOf linking (.fallback { r with specs := [] }) flat "live" items es flat es with
      | .error e => e
      | .ok _ => "admitted"
    | _ => "not linked") = "target spec" := kernel_rfl%

/-! ## The claim names what it does not cover -/

theorem good_claim : Claim subject "good" .Full [("constraints", 2)] (pendingOf subject "good") .safe :=
  claim (coverage := .full) kernel_rfl% good_safe

theorem named {scope pending out} : ¬ Claim subject "good" scope [] pending out := by
  intro h
  cases (claim_constraints h good_claim).2.1

theorem elsewhere {scope pending out} :
    ¬ Claim subject "good" scope [("constraints", 3)] pending out := by
  intro h
  have := (claim_constraints h good_claim).2.1
  simp at this

theorem omitted_instead {ks pending out} :
    ¬ Claim subject "good" (.Projected ("constraints", 2) []) ks pending out := by
  intro h
  cases (claim_constraints h good_claim).1

theorem never_both {scope ks pending tr f} :
    ¬ Claim subject "good" scope ks pending (.violation tr f) := claim_exclusive good_claim

theorem undescribed :
    describes subject "good" .Full [] .full = false ∧
    describes subject "good" .Full [("constraints", 2), ("constraints", 2)] .full = false ∧
    describes subject "good" (.Projected ("constraints", 2) []) [("constraints", 2)] .full = false ∧
    describes subject "good" .Full [("constraints", 2)] (.projected [("expect", 4)] []) = false ∧
    describes subject "missing" .Full [("constraints", 2)] .full = false := by decide +kernel

/-- The readers that know no constraints refuse the model. -/
theorem others_refuse :
    (read subject "good").toOption.isNone = true ∧
    (F0.Canonical.read subject "good").toOption.isNone = true := by decide +kernel

/-! ## `terminal` excuses a deadlock and nothing else -/

def ends : Program := program% "terminal.json" "ends"
def badEnd : Program := program% "terminal.json" "bad_end"
def badStart : Program := program% "terminal.json" "bad_start"
def badBeyond : Program := program% "terminal.json" "bad_beyond"
def stepsOn : Program := program% "terminal.json" "steps_on"
def halfDone : Program := program% "terminal.json" "half_done"
def faults : Program := program% "terminal.json" "faults"

theorem endsBound : Bound ending "ends" .full ends := ⟨kernel_rfl%, kernel_rfl%⟩
theorem badEndBound : Bound ending "bad_end" .full badEnd := ⟨kernel_rfl%, kernel_rfl%⟩
theorem badStartBound : Bound ending "bad_start" .full badStart := ⟨kernel_rfl%, kernel_rfl%⟩
theorem badBeyondBound : Bound ending "bad_beyond" .full badBeyond := ⟨kernel_rfl%, kernel_rfl%⟩
theorem stepsOnBound : Bound ending "steps_on" .full stepsOn := ⟨kernel_rfl%, kernel_rfl%⟩
theorem halfDoneBound : Bound ending "half_done" .full halfDone := ⟨kernel_rfl%, kernel_rfl%⟩
theorem faultsBound : Bound ending "faults" .full faults := ⟨kernel_rfl%, kernel_rfl%⟩

def covers (p : Program) (t : Tree) : Bool := p.starts.all t.has && clean p t t

theorem ends_safe : Safe ending "ends" .full :=
  safe endsBound (all := three) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)

/-- The terminal state breaks the invariant, and that is still a violation. -/
theorem bad_end_found :
    Violation ending "bad_end" .full [at' 2, at' 1, at' 0] (.predicateFalse 0) :=
  violation badEndBound kernel_rfl%

theorem bad_end_no_safe : ¬ Safe ending "bad_end" .full := fun s => exclusive s bad_end_found

theorem bad_start_no_safe : ¬ Safe ending "bad_start" .full := fun s =>
  exclusive s (violation (tr := [at' 2]) (f := .predicateFalse 0) badStartBound kernel_rfl%)

/-- `terminal` holds at 1, and the failure lies one step further. -/
theorem bad_beyond_found :
    Violation ending "bad_beyond" .full [at' 2, at' 1, at' 0] (.predicateFalse 0) :=
  violation badBeyondBound kernel_rfl%

/-- So a certificate may not stop at a terminal state that has successors. -/
theorem steps_on_needs_all :
    covers stepsOn three = true ∧
    covers stepsOn (.node (.node .leaf (at' 0) .leaf) (at' 1) .leaf) = false := by decide +kernel

theorem half_done_no_safe : ¬ Safe ending "half_done" .full := fun s =>
  exclusive s (violation (tr := [at' 1, at' 0]) (f := .deadlock) halfDoneBound kernel_rfl%)

theorem terminal_fault_no_safe : ¬ Safe ending "faults" .full := fun s =>
  exclusive s (violation (tr := [at' 2, at' 1, at' 0]) (f := .predicateFault 0) faultsBound
    kernel_rfl%)

def without (p : Program) : Program := { p with terminal := none }

/-- A program that drops the predicate, or names another, is not the one of the source. -/
theorem terminal_bound :
    read ending "ends" ≠ .ok (without ends) ∧
    read ending "ends" ≠ .ok { ends with terminal := some 0 } := by
  constructor <;> intro h <;>
    exact absurd (congrArg Program.terminal (Except.ok.inj (endsBound.1.symm.trans h))) (by decide +kernel)

theorem terminal_needed :
    covers (without ends) three = false ∧
    broken (without ends) [at' 2, at' 1, at' 0] .deadlock = true ∧
    broken ends [at' 2, at' 1, at' 0] .deadlock = false := by decide +kernel

/-- It is a part of the model, so the claim is `Full` and may not list it as an omission. -/
theorem ends_claim : Claim ending "ends" .Full [] (pendingOf ending "ends") .safe :=
  claim (coverage := .full) kernel_rfl% (safeC_of_safe ends_safe)

theorem terminal_no_omission {i rest ks pending out} :
    ¬ Claim ending "ends" (.Projected ("terminal", i) rest) ks pending out := by
  intro h
  cases (claim_constraints h ends_claim).1

/-! ## A `test` is no part of a model, and stays in the graph that a claim is about -/

def driving : Surface.Graph := inputGraph% "driven.json"
def steady : Program := program% "driven.json" "steady"
def climbs : Program := program% "driven.json" "climbs"

/-- The graph without its tests. -/
def untested (g : Surface.Graph) : Surface.Graph :=
  { g with files := g.files.map fun f => { f with ast.items := f.ast.items.filter (!isTest ·) } }

theorem steadyBound : Bound driving "steady" .full steady := ⟨kernel_rfl%, kernel_rfl%⟩
theorem climbsBound : Bound driving "climbs" .full climbs := ⟨kernel_rfl%, kernel_rfl%⟩

/-- The same model without the tests runs the same program. -/
theorem tests_unread : Bound (untested driving) "steady" .full steady := ⟨kernel_rfl%, kernel_rfl%⟩

theorem steady_claim : Claim driving "steady" .Full [] (pendingOf driving "steady") .safe :=
  claim (coverage := .full) kernel_rfl% (safeC_of_safe
    (safe steadyBound (all := three) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

/-- The plan has all items of the source, the two tests too. -/
theorem tests_kept : (admit driving "steady").toOption.map (fun p =>
      ((p.source.files.flatMap (·.ast.items)).countP isTest,
        (p.canonical.files.flatMap (·.ast.items)).countP isTest)) = some (2, 2) := by
  decide +kernel

/-- `expect = diverges` in a test excuses nothing. -/
theorem climbs_no_safe : ¬ Safe driving "climbs" .full := fun s =>
  exclusive s (violation (tr := [at' 2, at' 1, at' 0]) (f := .predicateFalse 0) climbsBound
    kernel_rfl%)

/-! ## An omission is always named, an empty one too -/

def empties : Program := program% "omitted.json" "empties"
def fair : Program := program% "omitted.json" "fair"
def ranked : Program := program% "omitted.json" "ranked"
def unlogged : Program := program% "omitted.json" "unlogged"
def logged : Program := program% "omitted.json" "logged"
def loggedBad : Program := program% "omitted.json" "logged_bad"
def logScope : F0.Canonical.Coverage := .projected [("log", 4)] []

def nothing : F0.Canonical.Coverage := .projected
  [("inductive", 4), ("step_properties", 5), ("properties", 6), ("fairness", 7), ("symmetry", 8)] []
def ranks : F0.Canonical.Coverage :=
  .projected [("properties", 4), ("fairness", 5), ("rankings", 6)] []

theorem emptiesBound : Bound omitting "empties" nothing empties := ⟨kernel_rfl%, kernel_rfl%⟩
theorem fairBound : Bound omitting "fair" (.projected [("fairness", 4)] []) fair :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem rankedBound : Bound omitting "ranked" ranks ranked := ⟨kernel_rfl%, kernel_rfl%⟩
theorem unloggedBound : Bound omitting "unlogged" (.projected [("hidden", 4)] []) unlogged :=
  ⟨kernel_rfl%, kernel_rfl%⟩
theorem loggedBound : Bound omitting "logged" logScope logged := ⟨kernel_rfl%, kernel_rfl%⟩
theorem loggedBadBound : Bound omitting "logged_bad" logScope loggedBad := ⟨kernel_rfl%, kernel_rfl%⟩

def four : Tree := .node three (at' 3) .leaf

theorem empties_claim : Claim omitting "empties"
    (.Projected ("inductive", 4) [("step_properties", 5), ("properties", 6), ("fairness", 7), ("symmetry", 8)])
    [] (pendingOf omitting "empties") .safe :=
  claim (coverage := nothing) kernel_rfl%
    (safeC_of_safe (safe emptiesBound (all := four) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

theorem fair_claim : Claim omitting "fair" (.Projected ("fairness", 4) []) []
    (pendingOf omitting "fair") .safe :=
  claim (coverage := .projected [("fairness", 4)] []) kernel_rfl%
    (safeC_of_safe (safe fairBound (all := four) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

theorem ranked_claim : Claim omitting "ranked"
    (.Projected ("properties", 4) [("fairness", 5), ("rankings", 6)]) []
    (pendingOf omitting "ranked") .safe :=
  claim (coverage := ranks) kernel_rfl%
    (safeC_of_safe (safe rankedBound (all := four) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

theorem unlogged_claim : Claim omitting "unlogged" (.Projected ("hidden", 4) []) []
    (pendingOf omitting "unlogged") .safe :=
  claim (coverage := .projected [("hidden", 4)] []) kernel_rfl%
    (safeC_of_safe (safe unloggedBound (all := four) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

theorem logged_claim : Claim omitting "logged" (.Projected ("log", 4) []) []
    (pendingOf omitting "logged") .safe :=
  claim (coverage := logScope) kernel_rfl%
    (safeC_of_safe (safe loggedBound (all := four) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

theorem log_not_checked {ks pending out} : ¬ Claim omitting "logged" .Full ks pending out := by
  intro h
  cases (claim_constraints h logged_claim).1

/-- A stuttering log decoder cannot mask a failure reached through next. -/
theorem logged_bad_found : Violation omitting "logged_bad" logScope
    [at' 3, at' 2, at' 1, at' 0] (.predicateFalse 0) :=
  violation loggedBadBound kernel_rfl%

/-- No claim about these models calls itself complete. -/
theorem never_full {ks pending out} :
    ¬ Claim omitting "empties" .Full ks pending out ∧ ¬ Claim omitting "fair" .Full ks pending out ∧
    ¬ Claim omitting "ranked" .Full ks pending out ∧ ¬ Claim omitting "unlogged" .Full ks pending out := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · cases (claim_constraints h empties_claim).1
  · cases (claim_constraints h fair_claim).1
  · cases (claim_constraints h ranked_claim).1
  · cases (claim_constraints h unlogged_claim).1

/-- Nor may a claim leave out the rankings, or the last empty list. -/
theorem all_named {ks pending out} :
    ¬ Claim omitting "ranked" (.Projected ("properties", 4) [("fairness", 5)]) ks pending out ∧
    ¬ Claim omitting "empties" (.Projected ("inductive", 4)
        [("step_properties", 5), ("properties", 6), ("fairness", 7)]) ks pending out := by
  constructor <;> intro h
  · have := (claim_constraints h ranked_claim).1
    simp at this
  · have := (claim_constraints h empties_claim).1
    simp at this

/-- The v1.0 reader refuses each of these models. -/
theorem prior_refuses :
    ["empties", "fair", "ranked", "unlogged"].all
      (fun m => (F0.Canonical.read omitting m).toOption.isNone) = true ∧
    (F0.Canonical.read ending "ends").toOption.isNone = true := by decide +kernel

/-- The second constructor of Reply and the first of Option have the same spelling. -/
private def checkNone (want : Ty) : M Core :=
  let s : Surface.Span := ⟨0, 4⟩
  let ctor := fun x => Surface.CtorDecl.mk ⟨x, s⟩ .none s
  let env : Env := {
    decls := [("Reply", .variant [ctor "Ready", ctor "None"]), ("Flag", .variant [ctor "On"])]
    aliases := [], funcs := [], acts := [] }
  (elaborator 2 env).check [] want (.mk (.path ⟨[⟨"None", s⟩], s⟩) s)

theorem none_in_reply : checkNone (.data 0) = .ok (.lit (.con 1 [])) := by rfl

theorem none_in_option : checkNone (.opt .int) = .ok (.lit (.con 0 [])) := by rfl

theorem no_none_in_flag :
    checkNone (.data 1) = .error (.construct "None without an expected type" ⟨0, 4⟩) := by rfl

end F0.V11.Controls
