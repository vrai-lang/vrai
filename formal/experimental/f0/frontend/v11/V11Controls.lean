import V11Cert
import V11Refuse
import CanonicalQuote
import SourceStatementV11

/-!
# Ways a constraint, a terminal state, an omission or a witness could hide a failure

Each is refuted for a model of `controls/constrained.spock`, `nat.spock`, `terminal.spock` or
`omitted.spock`, through the reader that the corpus uses. `controls.py` compiles this beside the
exported graphs.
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
  exact absurd (ok (at' 9) (by simp)) (by decide +kernel)

theorem hidden_successor_no_safe : ¬ SafeC subject "hidden_successor" .full := by
  rw [safeC_iff hiddenSuccessorBound]
  exact hidden_successor (v := at' 0) (w := at' 9) (by decide +kernel)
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
    whole { good with filters := [] } three = false ∧
    whole { good with filters := unsatisfiable.filters } three = false := by decide +kernel

theorem borrowed :
    whole unsatisfiable three = false ∧ whole hiddenStart three = false ∧
    whole hiddenSuccessor (.node .leaf (at' 0) .leaf) = false ∧
    whole maskedDeadlock three = false ∧ whole orderFault three = false ∧
    brokenC hiddenStart [at' 9] (.predicateFalse 0) = false ∧
    brokenC hiddenSuccessor [at' 9, at' 0] (.predicateFalse 0) = false ∧
    brokenC good [at' 2, at' 1, at' 0] .deadlock = false ∧
    brokenC cutOff [at' 2, at' 1, at' 0] .deadlock = false := by decide +kernel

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

/-! ## An omission is always named, an empty one too -/

def empties : Program := program% "omitted.json" "empties"
def fair : Program := program% "omitted.json" "fair"
def ranked : Program := program% "omitted.json" "ranked"
def unlogged : Program := program% "omitted.json" "unlogged"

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

end F0.V11.Controls
