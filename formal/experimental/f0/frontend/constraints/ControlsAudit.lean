import ConstraintControls
import ConstraintAudit

/-! Audits the controls and the general theorems a reader is asked to rely on. -/

open F0.Constrained in
run_cmd do
  for root in [``Controls.good_safe, ``Controls.cut_off_safe, ``Controls.unsatisfiable_no_safe,
      ``Controls.unsatisfiable_no_violation, ``Controls.hidden_start_no_safe,
      ``Controls.hidden_successor_no_safe, ``Controls.masked_deadlock_found,
      ``Controls.masked_deadlock_no_safe, ``Controls.intact, ``Controls.altered,
      ``Controls.borrowed, ``Controls.v1_refuses, ``Controls.named] do
    auditConstrained root [``Controls.subject]
  for root in [``Controls.order_fault_no_safe, ``Controls.order_stop_safe,
      ``Controls.late_fault_no_violation] do
    auditConstrained root [``Controls.subject]
  auditConstrained ``Controls.ambiguous_refused [``F0.Constrained.read]
  for root in [``unconstrained, ``reduction, ``filtered_nil, ``nil_filtered, ``hidden_start,
      ``hidden_successor, ``no_start, ``failing, ``exclusive, ``closure, ``violation,
      ``SourceDraft.claim_plain, ``SourceDraft.claim_constraints, ``SourceDraft.recover_fullC,
      ``SourceDraft.reserved] do
    auditConstrained root []
