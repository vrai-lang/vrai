import V11ComposeQuote
import V11Refuse
import CanonicalQuote
import ComposeStatementV11

/-!
# The targets of the two passes, by the one path

The four models of `V11HandleTargets`, the two of `V11SpecializeTargets` and the two of `V11RefineTargets` once
more, each by `compose` and `readR`. A model with handlers only, one with generic functions only and one with
neither have the verdicts that they had. `controls/compose/run.py` compiles this beside freshly exported graphs.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.ComposeTargets
open Surface (Graph)
open F0.Canonical (Coverage)
open F0.V11.Compose
open ComposeStatementV11

/-! ## Handlers only -/

def initOrder.graph : Graph := inputGraph% "init_order.json"
def initOrder.normal : Normal := composed% "init_order.json" "m"
def initOrder.context : RefineContext := composedContext% "init_order.json" "m"
def initOrder.states : Tree := tree% "init_order_m.cert.json"

theorem initOrderBound : BoundQ initOrder.graph "m" .finite .full initOrder.normal initOrder.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem initOrderSafe : SafeQ initOrder.graph "m" .finite .full :=
  safeQ (all := initOrder.states) initOrderBound (show closes _ _ = true from kernel_rfl%)

def twoCounters.graph : Graph := inputGraph% "two_counters.json"
def twoCounters.normal : Normal := composed% "two_counters.json" "m"
def twoCounters.context : RefineContext := composedContext% "two_counters.json" "m"
def twoCounters.states : Tree := tree% "two_counters_m.cert.json"

theorem twoCountersBound : BoundQ twoCounters.graph "m" .finite .full twoCounters.normal twoCounters.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem twoCountersSafe : SafeQ twoCounters.graph "m" .finite .full :=
  safeQ (all := twoCounters.states) twoCountersBound (show closes _ _ = true from kernel_rfl%)

def logs : Graph := inputGraph% "keyed_log.json"

def mem.normal : Normal := composed% "keyed_log.json" "mem"
def mem.context : RefineContext := composedContext% "keyed_log.json" "mem"
def mem.states : Tree := tree% "keyed_log_mem.cert.json"

theorem memBound : BoundQ logs "mem" .finite .full mem.normal mem.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem memSafe : SafeQ logs "mem" .finite .full :=
  safeQ (all := mem.states) memBound (show closes _ _ = true from kernel_rfl%)

def tail.normal : Normal := composed% "keyed_log.json" "tail"
def tail.context : RefineContext := composedContext% "keyed_log.json" "tail"
def tail.states : Tree := tree% "keyed_log_tail.cert.json"

theorem tailBound : BoundQ logs "tail" .finite .full tail.normal tail.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem tailSafe : SafeQ logs "tail" .finite .full :=
  safeQ (all := tail.states) tailBound (show closes _ _ = true from kernel_rfl%)

/-- The normal form is that of `Handle.normalize`, and the first pass gave the source. -/
theorem memAlone : ∃ h, Handle.normalize logs "mem" = .ok h ∧ mem.normal.graph = h.graph := by
  have good : (Handle.normalize logs "mem").toOption.isSome = true := kernel_rfl%
  cases e : Handle.normalize logs "mem" with
  | error => rw [e] at good; cases good
  | ok h =>
    obtain ⟨n, normal, same, _⟩ := compose_handled (g := logs) (m := "mem") kernel_rfl% kernel_rfl% e
    exact ⟨h, rfl, by rw [← same, Except.ok.inj (normal.symm.trans memBound.normal)]⟩

/-! ## Generic functions only -/

def pipeline : Graph := inputGraph% "generic_pipeline.json"

def calibrated.normal : Normal := composed% "generic_pipeline.json" "calibrated_batch"
def calibrated.context : RefineContext := composedContext% "generic_pipeline.json" "calibrated_batch"
def calibrated.states : Tree := tree% "generic_pipeline_calibrated_batch.cert.json"

theorem calibratedBound :
    BoundQ pipeline "calibrated_batch" .finite .full calibrated.normal calibrated.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem calibratedSafe : SafeQ pipeline "calibrated_batch" .finite .full :=
  safeQ (all := calibrated.states) calibratedBound (show closes _ _ = true from kernel_rfl%)

def unclipped.normal : Normal := composed% "generic_pipeline.json" "unclipped_gain"
def unclipped.context : RefineContext := composedContext% "generic_pipeline.json" "unclipped_gain"

theorem unclippedBound : BoundQ pipeline "unclipped_gain" .finite (.projected [("expect", 4)] [])
    unclipped.normal unclipped.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem unclippedFails : ViolationQ pipeline "unclipped_gain" .finite (.projected [("expect", 4)] [])
    (trace% "generic_pipeline_unclipped_gain.cert.json") (.state (.predicateFalse 0)) :=
  stateQ unclippedBound kernel_rfl%

/-! ## Neither

A claim about one of these is a claim of `RefineStatementV11`, word for word. -/

def racy : Graph := inputGraph% "increment_racy.json"
def peterson : Graph := inputGraph% "peterson.json"

theorem racyPlain {route idle bindings scope ks ps rs pending out} :
    Claim racy "two_threads" route idle bindings scope ks ps rs pending out ↔ idle = [] ∧ bindings = [] ∧
      (readR racy "two_threads" route).toOption.isSome = true ∧
        RefineStatementV11.Claim racy "two_threads" route scope ks ps rs pending out :=
  claim_plain kernel_rfl% kernel_rfl%

theorem petersonPlain {route idle bindings scope ks ps rs pending out} :
    Claim peterson "two_procs" route idle bindings scope ks ps rs pending out ↔ idle = [] ∧ bindings = [] ∧
      (readR peterson "two_procs" route).toOption.isSome = true ∧
        RefineStatementV11.Claim peterson "two_procs" route scope ks ps rs pending out :=
  claim_plain kernel_rfl% kernel_rfl%

end F0.V11.ComposeTargets
