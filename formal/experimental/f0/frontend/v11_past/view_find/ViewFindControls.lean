import ViewFiberControls
import V11Cert

/-! Replay only the data written by the proposal process. The programs,
keys and expected outcomes are fixed here independently of its output. -/

namespace F0.V11.ViewFindControls
open ViewFiber ViewFiber.Controls
set_option Elab.async false
set_option maxRecDepth 65536

def toggleStates : List V := trace% "toggle.states.json"
def toggleReps : List V := trace% "toggle.reps.json"
def splitStates : List V := trace% "split.states.json"
def splitReps : List V := trace% "split.reps.json"
def parityStates : List V := trace% "parity.states.json"
def parityReps : List V := trace% "parity.reps.json"

theorem toggle_safe :
    toggleStates = pair01 ∧ toggleReps = [state 0] ∧ toggle.Safe :=
  ⟨kernel_rfl%, kernel_rfl%, checkSafe_sound (p := toggle) (key := singleKey)
    (xs := toggleStates) (rs := toggleReps) kernel_rfl%⟩

theorem split_safe :
    splitStates = toggleStates ∧ splitReps = pair01 ∧ toggle.Safe :=
  ⟨kernel_rfl%, kernel_rfl%, checkSafe_sound (p := toggle) (key := shifted)
    (xs := splitStates) (rs := splitReps) kernel_rfl%⟩

theorem parity_safe :
    parityStates = four ∧ parityReps = pair01 ∧ modFour.Safe :=
  ⟨kernel_rfl%, kernel_rfl%, checkSafe_sound (p := modFour) (key := parity)
    (xs := parityStates) (rs := parityReps) kernel_rfl%⟩

-- The very same concrete states need not work with a different partition.
def otherStates : List V := trace% "inconsistent.states.json"
def otherReps : List V := trace% "inconsistent.reps.json"

theorem inconsistent_classes :
    otherStates = parityStates ∧ otherReps = [state 0, state 2] ∧
    valid modFour half otherStates = false ∧ checkSafe modFour half otherStates otherReps = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def jumpPath : List V := trace% "jump.trace.json"
def jumpTrail : List V := trace% "jump.keys.json"
def jumpReason : SourceSem.Failure := failure% "jump.trace.json"

theorem jump_failure :
    jumpPath = jumpTrace ∧ jumpTrail = jumpKeys ∧ jumpReason = .predicateFalse 0 ∧
    jumpPath.map shifted = jumpTrail.map SourceSem.Res.ok ∧ jump.Violation jumpPath.reverse jumpReason :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, checkFailure_sound (p := jump) (key := shifted)
    (ks := jumpTrail) (tr := jumpPath) (f := jumpReason) kernel_rfl%⟩

def trapPath : List V := trace% "trap.trace.json"
def trapTrail : List V := trace% "trap.keys.json"
def trapReason : SourceSem.Failure := failure% "trap.trace.json"

-- The deliberately wrong firstOnly stops on the starts alone. The only
-- successor of 0 has the same key. Discarding it loses the edge to 2.
theorem premature_stop :
    collision.starts = [state 0] ∧ collision.edges (state 0) = [state 1] ∧
    firstOnly collision half collision.starts = true ∧
    checkSafe collision half collision.starts collision.starts = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem trap_failure :
    trapPath = triple ∧ trapTrail = [.int 0, .int 0, .int 1] ∧ trapReason = .predicateFalse 0 ∧
    trapPath.map half = trapTrail.map SourceSem.Res.ok ∧ collision.Violation trapPath.reverse trapReason :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, checkFailure_sound (p := collision) (key := half)
    (ks := trapTrail) (tr := trapPath) (f := trapReason) kernel_rfl%⟩

def lanePath : List V := trace% "lanes.trace.json"
def laneTrail : List V := trace% "lanes.keys.json"
def laneReason : SourceSem.Failure := failure% "lanes.trace.json"

theorem lane_failure :
    lanePath = [state 0, state 2] ∧ laneTrail = laneKeys ∧ laneReason = .predicateFalse 0 ∧
    lanePath.map half = laneTrail.map SourceSem.Res.ok ∧ lanes.Violation lanePath.reverse laneReason :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, checkFailure_sound (p := lanes) (key := half)
    (ks := laneTrail) (tr := lanePath) (f := laneReason) kernel_rfl%⟩

-- Change only the target. The keys still match, but 1 owns the edge to 3.
def crossed := lanePath.set 1 (state 3)

theorem borrowed_refused :
    aligned half laneTrail crossed = true ∧ mem (state 3) (lanes.edges (state 1)) = true ∧
    mem (state 3) (lanes.edges (state 0)) = false ∧ checkFailure lanes half laneTrail crossed laneReason = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem stale_refused :
    checkFailure jump shifted (jumpTrail.set 1 (.int 2)) jumpPath jumpReason = false ∧
    checkFailure jump half jumpTrail jumpPath jumpReason = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem truncated_refused :
    checkSafe toggle singleKey (toggleStates.take 1) toggleReps = false ∧
    checkSafe toggle singleKey toggleStates [] = false ∧
    checkFailure collision half trapTrail.dropLast trapPath trapReason = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

end F0.V11.ViewFindControls
