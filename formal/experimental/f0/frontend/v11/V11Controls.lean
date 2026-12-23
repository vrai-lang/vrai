import V11Cert
import V11Refuse
import CanonicalQuote
import SourceStatementV11

/-!
# Ways a constraint or a witness could hide a failure

Each is refuted for a model of `controls/constrained.spock` or `controls/nat.spock`, through the
reader that the corpus uses. `controls.py` compiles this beside the exported graphs.
-/

namespace F0.V11.Controls
open SourceStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

def subject : Surface.Graph := inputGraph% "constrained.json"
def natural : Surface.Graph := inputGraph% "nat.json"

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

end F0.V11.Controls
