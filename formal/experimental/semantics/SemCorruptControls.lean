import SemCorrupt
import ScopeReceiptJoint

/-!
# Corruption controls on actual receipts (#581, #585)

`SemCorrupt.refusals` is empty on the lost update receipt, on a duplicate-invariant receipt
and on a generated-check receipt (39, 36 and 32 mutants), so every corruption that
`SemCorrupt` lists is refused. The receipts use the classifier's admitted
bindings, decided by the kernel. A consumer that builds a receipt from its own capture runs
the same `refusals` on it.

A different valid interleaving to the same failure is accepted, with the same failure,
source reading and length as the captured trace (`interleaving_not_detected`): only the
custody of the captured rows rules it out.
-/

namespace SourceSem.CorruptControls
open Surface Scope Scope.ReceiptJoint SourceSem SourceSem.Fixtures SourceSem.VerdictControls
open SourceSem.Outcome.Corrupt

/-! ## The lost update -/

theorem lost_update_refusals :
    refusals lim lostUpdate (engine "two_procs") violationReceipt = [] ∧
    (mutants violationReceipt).length = 39 := by
  rw [refusals_with, show admitted lim lostUpdate (engine "two_procs") = some bindingTwo from
    two_procs_bound]
  decide +kernel

/-- The interleaving where `b` reads first. -/
def otherInterleaving : List Val :=
  [state 0 [0, 0] [0, 0], state 0 [0, 1] [0, 0], state 0 [1, 1] [0, 0],
    state 1 [1, 2] [0, 0], state 1 [2, 2] [0, 0]]

def otherReceipt : Receipt Val :=
  ⟨bindingTwo, .failure (.predicateFalse 0) (.invariant lostOcc) otherInterleaving⟩

/-- A second valid trace to the same failure is accepted, and agrees with the captured
receipt on everything but its rows. -/
theorem interleaving_not_detected :
    otherReceipt.accepts lim lostUpdate (engine "two_procs")
      (Outcome.evidence lostUpdate "two_procs" bindingTwo) = true ∧
    otherInterleaving.length = twoProcs.length ∧ otherInterleaving ≠ twoProcs := by
  have a := accepts_with lim lostUpdate (engine "two_procs") otherReceipt
  rw [show (engine "two_procs").model = "two_procs" from rfl,
    show otherReceipt.binding = bindingTwo from rfl] at a
  rw [a, show admitted lim lostUpdate (engine "two_procs") = some bindingTwo from two_procs_bound]
  decide +kernel

/-! ## Duplicate invariants -/

def twiceBinding : Binding where
  mode := .engineLinked
  model := "twice"
  options := (engine "twice").options
  invariants := [⟨.invariants, 2, 0, ["State", "small"], 501, 513⟩,
    ⟨.invariants, 2, 1, ["State", "small"], 515, 527⟩]
  assumptions := []
  generated := []
  deadlock := .explicit 3 false 545 550
  slots := [.request 0, .request 1]

theorem twice_bound : Bound lim dupRequests (engine "twice") twiceBinding := by decide +kernel

def twiceReceipt : Receipt Val :=
  ⟨twiceBinding, .failure (.predicateFalse 0) (.invariant ⟨.invariants, 2, 0, ["State", "small"], 501, 513⟩) twice⟩

/-- The same name, read as the second occurrence. -/
def twiceSecond : Receipt Val :=
  ⟨twiceBinding, .failure (.predicateFalse 0) (.invariant ⟨.invariants, 2, 1, ["State", "small"], 515, 527⟩) twice⟩

/-- Occurrence 0 is accepted. The same name read as occurrence 1 is refused, as is every
other mutant. -/
theorem twice_refusals :
    twiceReceipt.accepts lim dupRequests (engine "twice")
      (Outcome.evidence dupRequests "twice" twiceBinding) = true ∧
    twiceSecond.accepts lim dupRequests (engine "twice")
      (Outcome.evidence dupRequests "twice" twiceBinding) = false ∧
    refusals lim dupRequests (engine "twice") twiceReceipt = [] ∧
    (mutants twiceReceipt).length = 36 := by
  have a := accepts_with lim dupRequests (engine "twice") twiceReceipt
  have b := accepts_with lim dupRequests (engine "twice") twiceSecond
  rw [show (engine "twice").model = "twice" from rfl,
    show twiceReceipt.binding = twiceBinding from rfl] at a
  rw [show (engine "twice").model = "twice" from rfl,
    show twiceSecond.binding = twiceBinding from rfl] at b
  rw [a, b, refusals_with, show admitted lim dupRequests (engine "twice") = some twiceBinding
    from twice_bound]
  decide +kernel

/-! ## The generated check -/

def pastBoundBinding : Binding where
  mode := .engineLinked
  model := "past_bound"
  options := (engine "past_bound").options
  invariants := [⟨.invariants, 2, 0, ["State", "small"], 431, 443⟩]
  assumptions := []
  generated := [⟨0, "x", 0, 100, 105⟩]
  deadlock := .explicit 3 false 461 466
  slots := [.generated, .request 0]

theorem past_bound_bound : Bound lim rangeTrace (engine "past_bound") pastBoundBinding := by
  decide +kernel

def pastBoundReceipt : Receipt Val := ⟨pastBoundBinding, .failure (.predicateFalse 0) .generated pastBound⟩

theorem past_bound_refusals :
    pastBoundReceipt.accepts lim rangeTrace (engine "past_bound")
      (Outcome.evidence rangeTrace "past_bound" pastBoundBinding) = true ∧
    refusals lim rangeTrace (engine "past_bound") pastBoundReceipt = [] ∧
    (mutants pastBoundReceipt).length = 32 := by
  have a := accepts_with lim rangeTrace (engine "past_bound") pastBoundReceipt
  rw [show (engine "past_bound").model = "past_bound" from rfl,
    show pastBoundReceipt.binding = pastBoundBinding from rfl] at a
  rw [a, refusals_with, show admitted lim rangeTrace (engine "past_bound") =
    some pastBoundBinding from past_bound_bound]
  decide +kernel

end SourceSem.CorruptControls

#print axioms SourceSem.CorruptControls.lost_update_refusals
#print axioms SourceSem.CorruptControls.interleaving_not_detected
#print axioms SourceSem.CorruptControls.twice_bound
#print axioms SourceSem.CorruptControls.twice_refusals
#print axioms SourceSem.CorruptControls.past_bound_bound
#print axioms SourceSem.CorruptControls.past_bound_refusals
