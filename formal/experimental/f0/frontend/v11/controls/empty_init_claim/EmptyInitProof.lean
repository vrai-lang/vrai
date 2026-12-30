import CanonicalQuote
import V11Cert
import EmptyInitStatementV11

/-! Check the initializer before importing any test comparison or release code. -/
namespace EmptyInitControls
open F0.V11 EmptyInitStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def subject : Surface.Graph := inputGraph% "graph.json"
def statelessGraph : Surface.Graph := inputGraph% "assume.json"

open Lean in
deriving instance ToExpr for Start

-- The elaborator only supplies a literal. The kernel must recover that
-- same value from the exact graph for an arbitrary continuation.
open Lean Elab Term in
elab "startFor% " model:str : term => do
  let .ok s := atInit (← graphFile "graph.json") model.getString Load.ok
    | throwError "did not reach the initializer"
  return toExpr s

def disabled : Start := startFor% "empty"

theorem inherited : Claim subject "empty" 2 [] :=
  certify disabled kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

theorem shifted : Claim subject "shifted" 3 [] :=
  certify (startFor% "shifted") kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

theorem assumed : Claim subject "assumed" 2 [] :=
  certify (startFor% "assumed") kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

theorem filtered : Claim subject "filtered_zero" 2 [("constraints", 3)] :=
  certify (startFor% "filtered_zero") kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

-- There is no generated state on which the faulting constraint could run.
theorem beforeFilter : Claim subject "constraint_empty" 2 [("constraints", 3)] :=
  certify (startFor% "constraint_empty") kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

-- The initializer result is independent of the expectation value.
theorem wantsOk : Claim subject "want_ok" 2 [] :=
  certify (startFor% "want_ok") kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

theorem wantsInvariant : Claim subject "want_invariant" 2 [] :=
  certify (startFor% "want_invariant") kernel_rfl% (fun _ _ => kernel_rfl%) kernel_rfl% kernel_rfl%

theorem outsideScope {g m pos ks} (no : describes g m pos ks = false) : ¬ Claim g m pos ks := by
  rintro ⟨p, fs, s, d, _⟩
  have yes : describes g m pos ks = true := by
    simp only [describes, d.prepared, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
    exact ⟨⟨⟨d.inherited, d.constraints⟩, d.pending⟩, d.omissions⟩
  cases no.symm.trans yes

example : ¬ Claim subject "empty" 3 [] := outsideScope kernel_rfl%
example : ¬ Claim subject "shifted" 2 [] := outsideScope kernel_rfl%
example : ¬ Claim subject "filtered_zero" 2 [] := outsideScope kernel_rfl%
example : ¬ Claim subject "filtered_zero" 2 [("constraints", 2)] := outsideScope kernel_rfl%
example : ¬ Claim subject "with_property" 2 [] := outsideScope kernel_rfl%
example : ¬ Claim subject "with_fairness" 2 [] := outsideScope kernel_rfl%
example : ¬ Claim subject "with_view" 2 [] := outsideScope kernel_rfl%
example : expectPosition statelessGraph "expects_ok" = none := kernel_rfl%
example : ¬ Claim statelessGraph "expects_ok" 4 [] := outsideScope kernel_rfl%
example : ¬ Claim { subject with files := subject.files ++ subject.files } "empty" 2 [] :=
  outsideScope kernel_rfl%

def observe (s : Start) : Load Run := do
  assumptions s.base.prog 0 s.predicates
  pure (generate s)

def zero : Load Run → Bool
  | .ok (.done [] false) => true
  | _ => false

theorem notZero {g m pos ks} (no : zero (atInit g m observe) = false) : ¬ Claim g m pos ks := by
  rintro ⟨p, fs, s, d, _⟩
  rw [d.linked _ observe] at no
  simp only [observe, d.held, d.generated] at no <;> cases no

-- All four candidates are generated even though no start survives the filter.
def state (n : Int) : V := .con 0 [.int n]
example : atInit subject "excluded" observe =
    .ok (.done [state 0, state 1, state 2, state 3] false) := kernel_rfl%
example : ¬ Claim subject "excluded" 2 [("constraints", 3)] := notZero kernel_rfl%
example : ¬ Claim subject "constraint_fault" 2 [("constraints", 3)] := notZero kernel_rfl%
example : ¬ Claim subject "earlier_violation" 2 [("constraints", 3)] := notZero kernel_rfl%
example : ¬ Claim subject "late_fault" 2 [("constraints", 3)] := notZero kernel_rfl%
example : ¬ Claim subject "admitted" 2 [] := notZero kernel_rfl%

-- The first arm fails a require. The second faults, so an empty list alone is insufficient.
example : atInit subject "disabled_then_fault" observe = .ok (.done [] true) := kernel_rfl%
example : ¬ Claim subject "disabled_then_fault" 2 [] := notZero kernel_rfl%
example : ¬ Claim subject "fault" 2 [] := notZero kernel_rfl%
example : atInit subject "masked_fault" observe = .stop (.assumptionFalse 1) := kernel_rfl%
example : atInit subject "assumption_fault" observe = .stop (.assumptionFault 1) := kernel_rfl%
example : ¬ Claim subject "contradicted" 2 [] := notZero kernel_rfl%
example : ¬ Claim subject "masked_fault" 2 [] := notZero kernel_rfl%
example : ¬ Claim subject "assumption_fault" 2 [] := notZero kernel_rfl%

example : run disabled.base.prog 0 [] (.call disabled.init []) = .gap .fuel := kernel_rfl%
example : zero (.ok (.gap .fuel)) = false := kernel_rfl%
example : zero (.gap .fuel) = false := kernel_rfl%
example : zero (.stop .emptyStart) = false := kernel_rfl%

/-- A genuine, projected safety proof for the mismatch. There is one start
and both states of the toggle are checked. -/
def admittedProgram : Program := program% "graph.json" "admitted"
def both : Tree := .node (.node .leaf (state 0) .leaf) (state 1) .leaf

theorem admittedBound : Bound subject "admitted" (.projected [("expect", 2)] []) admittedProgram :=
  ⟨kernel_rfl%, kernel_rfl%⟩

example : admittedProgram.starts = [state 0] := kernel_rfl%

theorem success : SourceStatementV11.Claim subject "admitted" (.Projected ("expect", 2) []) [] [] .safe := by
  have settled : SourceStatementV11.pendingOf subject "admitted" = [] := kernel_rfl%
  rw [← settled]
  exact SourceStatementV11.claim (coverage := .projected [("expect", 2)] []) kernel_rfl%
    (safeC_of_safe (safe admittedBound (all := both) kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)))

end EmptyInitControls
