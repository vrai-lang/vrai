import SemVerdict
import SemFixtures

/-!
# Source verdict instances and controls (#581)

The lost update as the first instances, matching the bridge tests of #585: the three
states of `one_proc` as a closure certificate, and the five-state trace the Rust engine
reports for `two_procs`, start first, replayed to its `State::no_lost_update` failure.
The states are written out as values here, not found by search. Each control changes one
thing and must be rejected.
-/

namespace SourceSem.VerdictControls
open Surface SourceSem SourceSem.Fixtures

def pc (i : Nat) : Val := .ctor "Pc" i .nil
def proc (i : Nat) : Val := .atom "Proc" i

/-- A lost update state: the counter, then each process's program counter (0 `Read`,
1 `Write`, 2 `Done`) and register, by process position. -/
def state (x : Int) (pcs : List Nat) (regs : List Int) : Val :=
  .record "State" ["x", "pc", "reg"] (.ofList [.int x,
    .map (.ofList ((List.range pcs.length).map proc)) (.ofList (pcs.map pc)),
    .map (.ofList ((List.range regs.length).map proc)) (.ofList (regs.map .int))])

/-! ## Closure: one_proc -/

/-- The three states of `one_proc`. -/
def oneProc : List Val := [state 0 [0] [0], state 0 [1] [0], state 1 [2] [0]]

theorem one_proc_closure : checkSafe lostUpdate "one_proc" oneProc = true := by decide +kernel

theorem one_proc_safe : Safe lostUpdate "one_proc" := closure_safe one_proc_closure

/-- Removing any required state invalidates the certificate. -/
theorem one_proc_needs_each :
    checkSafe lostUpdate "one_proc" (oneProc.eraseIdx 0) = false ∧
    checkSafe lostUpdate "one_proc" (oneProc.eraseIdx 1) = false ∧
    checkSafe lostUpdate "one_proc" (oneProc.eraseIdx 2) = false := by decide +kernel

/-- The same states do not certify the other model. -/
theorem one_proc_not_two : checkSafe lostUpdate "two_procs" oneProc = false := by
  decide +kernel

/-! ## Replay: two_procs -/

/-- The trace the engine reports for `two_procs`, start first: `a` reads, `b` reads, `a`
writes, `b` writes. -/
def twoProcs : List Val :=
  [state 0 [0, 0] [0, 0], state 0 [1, 0] [0, 0], state 0 [1, 1] [0, 0],
    state 1 [2, 1] [0, 0], state 1 [2, 2] [0, 0]]

/-- `State::no_lost_update` is invariant occurrence 0 and, with no bounded state field,
physical slot 0. -/
def lost : Failure := .predicateFalse 0

theorem two_procs_replay_checked : checkReplay lostUpdate "two_procs" twoProcs lost = true := by
  decide +kernel

theorem two_procs_replay : Replay lostUpdate "two_procs" twoProcs lost :=
  checkReplay_sound two_procs_replay_checked

theorem two_procs_violation : Violation lostUpdate "two_procs" twoProcs.reverse lost :=
  replay_violation two_procs_replay

theorem two_procs_slot : namesSlot lostUpdate "two_procs" lost (.request 0) = true := by
  decide +kernel

/-- The failure is a false invariant at its first slot, with no fault and no deadlock. -/
theorem two_procs_explained :
    match load lostUpdate "two_procs" with
    | .ready ctx _ => ∃ w, twoProcs.getLast? = some w ∧ Diagnosis ctx w (some lost)
    | _ => False := replay_explained two_procs_replay

/-- The other interleaving, where `b` reads first, replays too. Replay checks a trace against
the source semantics; it does not pin which trace the engine reported. That binding is
#585 B3. -/
theorem other_interleaving :
    checkReplay lostUpdate "two_procs"
      [state 0 [0, 0] [0, 0], state 0 [0, 1] [0, 0], state 0 [1, 1] [0, 0],
        state 1 [1, 2] [0, 0], state 1 [2, 2] [0, 0]] lost = true := by decide +kernel

/-! ## Replay controls -/

theorem dropped_state : checkReplay lostUpdate "two_procs" (twoProcs.eraseIdx 2) lost = false := by
  decide +kernel

theorem reordered_steps :
    checkReplay lostUpdate "two_procs"
      [state 0 [0, 0] [0, 0], state 0 [1, 1] [0, 0], state 0 [1, 0] [0, 0],
        state 1 [2, 1] [0, 0], state 1 [2, 2] [0, 0]] lost = false := by decide +kernel

theorem stops_early : checkReplay lostUpdate "two_procs" (twoProcs.take 4) lost = false := by
  decide +kernel

theorem substituted_failure :
    checkReplay lostUpdate "two_procs" twoProcs (.predicateFalse 1) = false ∧
    checkReplay lostUpdate "two_procs" twoProcs (.predicateFault 0) = false ∧
    checkReplay lostUpdate "two_procs" twoProcs .deadlock = false ∧
    checkReplay lostUpdate "two_procs" twoProcs .stepFault = false := by decide +kernel

theorem wrong_slot : namesSlot lostUpdate "two_procs" lost .generated = false ∧
    namesSlot lostUpdate "two_procs" lost (.request 1) = false := by decide +kernel

theorem substituted_model : checkReplay lostUpdate "one_proc" twoProcs lost = false := by
  decide +kernel

/-- A changed write guard: a write needs its register to match the counter. The reported
trace's last step is no longer legal. -/
theorem changed_guard : checkReplay lostUpdateGuard "two_procs" twoProcs lost = false := by
  decide +kernel

/-- The changed model reaches 12 states, the count of distinct states the engine reports
for the original run when it stops at the failure, so a state count cannot tell them apart. -/
theorem changed_guard_states : (reach lostUpdateGuard "two_procs" 64).length = 12 := by
  decide +kernel

/-! ## Duplicate requests

`dup_requests.spock` requests the same invariant twice. The two occurrences share one
declaration and differ in index and written span. The first false slot wins, so a replay
names request 0, and naming request 1 is rejected. -/

def counter (x : Int) : Val := .record "State" ["x"] (.ofList [.int x])

/-- Each request occurrence: its index, its written span, and its declaration's span. -/
def requestIds (g : Graph) (m : String) : List (Nat × (Nat × Nat) × (Nat × Nat)) :=
  match load g m with
  | .ready ctx _ => ctx.frame.requests.map fun (o, f) =>
      (o.index, (o.span.lo, o.span.hi), (f.span.lo, f.span.hi))
  | _ => []

/-- Two occurrences, indices 0 and 1, with one declaration span, two written spans, and
neither written span equal to the declaration's. -/
def twoOccurrences : List (Nat × (Nat × Nat) × (Nat × Nat)) → Bool
  | [(0, w0, d0), (1, w1, d1)] => d0 == d1 && w0 != w1 && w0 != d0 && w1 != d1
  | _ => false

theorem twice_occurrences : twoOccurrences (requestIds dupRequests "twice") = true := by
  decide +kernel

def twice : List Val := [counter 0, counter 1, counter 2]

theorem twice_replay : checkReplay dupRequests "twice" twice (.predicateFalse 0) = true := by
  decide +kernel

theorem twice_first : namesSlot dupRequests "twice" (.predicateFalse 0) (.request 0) = true ∧
    namesSlot dupRequests "twice" (.predicateFalse 0) (.request 1) = false := by decide +kernel

/-- A trace that runs past the first failure: its last state fails too, but the state before
it is not clean, so the clean-prefix check rejects it. -/
theorem twice_dirty_prefix :
    checkReplay dupRequests "twice" (twice ++ [counter 3]) (.predicateFalse 0) = false := by
  decide +kernel

theorem twice_not_second :
    checkReplay dupRequests "twice" twice (.predicateFalse 1) = false := by decide +kernel

/-! ## A generated check fails

`range_trace.spock` steps its counter from 2 to 4 past the declared `0..=3`. The engine
reports `State.x: 0..=3`. That is the generated slot 0, ahead of the invariant in slot 1,
which still holds. -/

def pastBound : List Val := [counter 0, counter 2, counter 4]

theorem past_bound_replay :
    checkReplay rangeTrace "past_bound" pastBound (.predicateFalse 0) = true := by decide +kernel

theorem past_bound_generated :
    namesSlot rangeTrace "past_bound" (.predicateFalse 0) .generated = true ∧
    namesSlot rangeTrace "past_bound" (.predicateFalse 0) (.request 0) = false := by
  decide +kernel

theorem past_bound_not_invariant :
    checkReplay rangeTrace "past_bound" pastBound (.predicateFalse 1) = false := by decide +kernel

end SourceSem.VerdictControls

#print axioms SourceSem.diagnose_explains
#print axioms SourceSem.closure_checks
#print axioms SourceSem.closure_safe
#print axioms SourceSem.checkReplay_sound
#print axioms SourceSem.replay_violation
#print axioms SourceSem.replay_explains
#print axioms SourceSem.VerdictControls.one_proc_safe
#print axioms SourceSem.VerdictControls.one_proc_needs_each
#print axioms SourceSem.VerdictControls.one_proc_not_two
#print axioms SourceSem.VerdictControls.two_procs_replay
#print axioms SourceSem.VerdictControls.two_procs_violation
#print axioms SourceSem.VerdictControls.two_procs_slot
#print axioms SourceSem.VerdictControls.two_procs_explained
#print axioms SourceSem.VerdictControls.dropped_state
#print axioms SourceSem.VerdictControls.reordered_steps
#print axioms SourceSem.VerdictControls.stops_early
#print axioms SourceSem.VerdictControls.substituted_failure
#print axioms SourceSem.VerdictControls.wrong_slot
#print axioms SourceSem.VerdictControls.substituted_model
#print axioms SourceSem.VerdictControls.changed_guard
#print axioms SourceSem.VerdictControls.changed_guard_states
#print axioms SourceSem.VerdictControls.twice_occurrences
#print axioms SourceSem.VerdictControls.twice_replay
#print axioms SourceSem.VerdictControls.twice_first
#print axioms SourceSem.VerdictControls.twice_dirty_prefix
#print axioms SourceSem.VerdictControls.twice_not_second
#print axioms SourceSem.VerdictControls.other_interleaving
#print axioms SourceSem.VerdictControls.past_bound_replay
#print axioms SourceSem.VerdictControls.past_bound_generated
#print axioms SourceSem.VerdictControls.past_bound_not_invariant
