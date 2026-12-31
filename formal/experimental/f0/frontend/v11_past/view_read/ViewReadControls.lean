import ViewRead
import ViewFiberControls
import CanonicalQuote
import V11Cert

namespace F0.V11.ViewRead.Controls
open Surface ViewFiber
open ViewFiber.Controls (state counter fieldN singleKey shifted pair01 jumpTrace jumpKeys triple firstOnly)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

-- In both cases the start fails small immediately. The clean self-loop at 0 is
-- unreachable from 2. Only the concrete list and key differ below.
def loops : Program := { counter fieldN with starts := [state 2] }
def reps := [state 0]
def outside := [state 2]
def uncovered := [state 2, state 0]

def withoutSubset (p : Program) (key : Key) (xs rs : List V) : Bool :=
  valid p key xs && includesKeys key rs p.starts && rs.all (cleanRep p key rs)

def withoutCoverage (p : Program) (key : Key) (xs rs : List V) : Bool :=
  valid p key xs && containsAll xs rs && rs.all (cleanRep p key rs)

theorem representative_outside :
    loops.Violation [state 2] (.predicateFalse 0) ∧
    valid loops singleKey outside = true ∧ containsAll outside reps = false ∧
    includesKeys singleKey reps loops.starts = true ∧
    reps.all (cleanRep loops singleKey reps) = true ∧
    checkSafe loops singleKey outside reps = false ∧
    withoutSubset loops singleKey outside reps = true := by
  constructor
  · apply broken_sound
    decide +kernel
  · decide +kernel

theorem uncovered_start :
    loops.Violation [state 2] (.predicateFalse 0) ∧
    valid loops shifted uncovered = true ∧ containsAll uncovered reps = true ∧
    includesKeys shifted reps loops.starts = false ∧
    reps.all (cleanRep loops shifted reps) = true ∧
    checkSafe loops shifted uncovered reps = false ∧
    withoutCoverage loops shifted uncovered reps = true := by
  constructor
  · apply broken_sound
    decide +kernel
  · decide +kernel

def original : Graph := inputGraph% "duties.json"
def wrong : Graph := inputGraph% "wrong.json"

-- Print the refusal before any subsequent kernel checks.
def probe (g : Graph) (m : String) : String :=
  match resolve g m with
  | .error (.admission e) => "admission: " ++ e
  | .error (.gap (.frame why)) => "frame: " ++ why
  | .error (.gap (.name n)) => "name: " ++ n
  | .error (.gap (.construct rule span)) => s!"{rule} at {span.lo}-{span.hi}"
  | .error (.gap .fuel) => "fuel"
  | .error (.stop _) => "loader stop"
  | .ok x => s!"slot {x.site.slot} {x.site.owner}::{x.site.name} function {x.index}"

#eval probe original "viewed_ok"
#eval probe original "viewed_bad"
#eval probe wrong "viewed_bad"

def selection (g : Graph) (m : String) (n : Int) : Bool :=
  match resolve g m with
  | .error _ => false
  | .ok x =>
    x.site.slot == 2 && x.site.writer == .model "viewed_ok" 9 0 &&
    x.site.owner == "State" && x.site.name == "key" &&
    mem (state 0) x.program.starts && mem (state n) (x.program.edges (state 0)) &&
    aligned x.key [.int 1, .int (n + 1)] [state 0, state n]

theorem selected :
    selection original "viewed_ok" 1 = true ∧
    selection original "viewed_bad" 2 = true ∧
    resolve wrong "viewed_bad" = .error (.admission "view owner") :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def changed : Graph := inputGraph% "changed.json"
def cycle : Graph := inputGraph% "cycle.json"
def fault : Graph := inputGraph% "fault.json"

def observe (g : Graph) (m : String) (test : Input → Bool) : Bool :=
  match resolve g m with
  | .ok x => test x
  | .error _ => false

def smallFails := SourceSem.Failure.predicateFalse 0

theorem ordinary_refusal :
    V11.read original "viewed_ok" = .error (.admission "unknown: view") ∧
    V11.read original "viewed_bad" = .error (.admission "unknown: view") :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem toggle :
    observe original "viewed_ok" (fun x =>
      mem (state 0) (x.program.edges (state 1)) &&
      aligned x.key [.int 1, .int 2] pair01) = true ∧
    check original "viewed_ok" (.safe pair01 pair01) = some .safe ∧
    check original "viewed_ok" (.safe pair01 reps) = none ∧
    check original "viewed_ok" (.safe reps reps) = none ∧
    check original "viewed_ok" (.failure jumpKeys jumpTrace smallFails) = none :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem toggle_safe :
    ∃ x, resolve original "viewed_ok" = .ok x ∧ Binding original "viewed_ok" x ∧
      x.program.Safe := by
  obtain ⟨x, read, bound, _, safe⟩ := safe_sound toggle.2.1
  exact ⟨x, read, bound, safe⟩

theorem jump :
    check original "viewed_bad" (.safe jumpTrace jumpTrace) = none ∧
    check original "viewed_bad" (.failure jumpKeys jumpTrace smallFails) =
      some (.violation smallFails) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem jump_violation :
    ∃ x, resolve original "viewed_bad" = .ok x ∧ Binding original "viewed_bad" x ∧
      [state 0, state 2].map x.key = [SourceSem.Res.ok (.int 1), .ok (.int 3)] ∧
      x.program.Violation [state 2, state 0] (.predicateFalse 0) := by
  obtain ⟨x, read, bound, _, keys, violation⟩ := failure_sound jump.2
  exact ⟨x, read, bound, keys, violation⟩

-- Only the inherited key body changed. The same concrete lift still works.
theorem stale_keys :
    check changed "viewed_bad" (.failure jumpKeys jumpTrace smallFails) = none ∧
    check changed "viewed_bad" (.failure [.int 2, .int 4] jumpTrace smallFails) =
      some (.violation smallFails) :=
  ⟨kernel_rfl%, kernel_rfl%⟩

def halfKeys : List V := [.int 0, .int 0, .int 1]

-- The weak rule drops 1, the only predecessor of 2. Full concrete
-- closure alone cannot help if agreement on successor keys is dropped.
theorem collision :
    observe cycle "viewed_bad" (fun x =>
      firstOnly x.program x.key reps && mem (state 0) (x.program.edges (state 2)) &&
      triple.all (closedAt x.program x.key triple) &&
      !ViewFiber.agrees x.program x.key (state 0) (state 1)) = true ∧
    check cycle "viewed_bad" (.safe reps reps) = none ∧
    check cycle "viewed_bad" (.safe triple reps) = none ∧
    check cycle "viewed_bad" (.failure halfKeys triple smallFails) =
      some (.violation smallFails) :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem hidden_violation :
    ∃ x, resolve cycle "viewed_bad" = .ok x ∧ Binding cycle "viewed_bad" x ∧
      triple.map x.key = halfKeys.map SourceSem.Res.ok ∧
      x.program.Violation [state 2, state 1, state 0] smallFails := by
  obtain ⟨x, read, bound, _, keys, violation⟩ := failure_sound collision.2.2.2
  exact ⟨x, read, bound, keys, violation⟩

theorem wrong_owner :
    check wrong "viewed_ok" (.safe pair01 pair01) = none ∧
    check wrong "viewed_bad" (.failure jumpKeys jumpTrace smallFails) = none :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- The key method itself is well typed. Its 0 / 0 is a fault, even
-- though the underlying program still replays a concrete violation.
theorem key_fault :
    observe fault "viewed_bad" (fun x =>
      (x.key (state 0) matches .fault) && broken x.program jumpTrace.reverse smallFails &&
      sameValue (x.key (state 2)) (.ok (.int 1))) = true ∧
    check fault "viewed_ok" (.safe pair01 pair01) = none ∧
    check fault "viewed_bad" (.failure [.int 0, .int 1] jumpTrace smallFails) = none :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

end F0.V11.ViewRead.Controls
