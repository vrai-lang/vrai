import V11RefineQuote
import CanonicalQuote
import RefineStatementV11

/-!
# Refinement maps of the corpus

- `peterson.spock::two_procs` refines `lock::main` via `State::as_lock`.
- `increment_locked.spock::two_threads` refines `increment_abstract::main` via `State::as_abstract` and
  `increment_racy::main` via `State::as_racy`.
- `increment_racy.spock::two_threads` does not refine `increment_abstract::main` via `State::as_abstract`:
  both threads read 0, and the second write is lost.

`controls/refine/run.py` compiles this beside the exported graphs and the state sets and the trace that
`V11RefineSearch` proposes.
-/

namespace F0.V11.RefineTargets
open RefineStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

/-- What the source says of its requests: the occurrence, the paths as written, and the files that declare
the spec, the map and the spec's `init` and `next`. -/
def Request.source (q : Request) : Occurrence × List String × List String × List String :=
  (q.at_, q.written.spec.segments.map (·.text), q.written.map.segments.map (·.text),
    [q.specFile, q.mapFile, q.initFile, q.nextFile])

def sources (g : Surface.Graph) (m : String) :
    Except String (List (Occurrence × List String × List String × List String)) :=
  (requests g m).map (·.map Request.source)

/-! ## Peterson's algorithm is a lock -/

def peterson : Surface.Graph := inputGraph% "peterson.json"
def petersonContext : RefineContext := refine% "peterson.json" "two_procs"
def petersonStates : Tree := tree% "peterson.cert.json"

theorem peterson_source : sources peterson "two_procs" = .ok
    [(⟨3, 0⟩, ["lock", "main"], ["State", "as_lock"], ["spock/specs/lock.spock", "spock/specs/peterson.spock",
      "spock/specs/lock.spock", "spock/specs/lock.spock"])] := kernel_rfl%

theorem petersonBound : BoundR peterson "two_procs" .finite petersonContext.steps.context.base.scope
    petersonContext := ⟨kernel_rfl%, rfl⟩

theorem peterson_safe : SafeR peterson "two_procs" .finite petersonContext.steps.context.base.scope :=
  closedR (all := petersonStates) petersonBound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

theorem peterson_open : pendingOf peterson "two_procs" .finite .safe = [] := kernel_rfl%

/-- Nothing is left out: the states, the steps and the one request. -/
theorem peterson_claim : Claim peterson "two_procs" .finite .Full [] none [(⟨3, 0⟩, .selected)] [] .safe :=
  peterson_open ▸ claim (coverage := petersonContext.steps.context.base.scope) kernel_rfl% peterson_safe

/-! ## The locked counter refines both specs -/

def locked : Surface.Graph := inputGraph% "increment_locked.json"
def lockedContext : RefineContext := refine% "increment_locked.json" "two_threads"
def lockedStates : Tree := tree% "increment_locked.cert.json"

theorem locked_source : sources locked "two_threads" = .ok
    [(⟨2, 0⟩, ["increment_abstract", "main"], ["State", "as_abstract"], ["spock/specs/increment_abstract.spock",
      "spock/specs/increment_locked.spock", "spock/specs/increment_abstract.spock",
      "spock/specs/increment_abstract.spock"]),
     (⟨2, 1⟩, ["increment_racy", "main"], ["State", "as_racy"], ["spock/specs/increment_racy.spock",
      "spock/specs/increment_locked.spock", "spock/specs/increment_racy.spock",
      "spock/specs/increment_racy.spock"])] := kernel_rfl%

theorem lockedBound : BoundR locked "two_threads" .finite lockedContext.steps.context.base.scope
    lockedContext := ⟨kernel_rfl%, rfl⟩

theorem locked_safe : SafeR locked "two_threads" .finite lockedContext.steps.context.base.scope :=
  closedR (all := lockedStates) lockedBound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

theorem locked_open : pendingOf locked "two_threads" .finite .safe = [] := kernel_rfl%

theorem locked_claim : Claim locked "two_threads" .finite .Full [] none
    [(⟨2, 0⟩, .selected), (⟨2, 1⟩, .selected)] [] .safe :=
  locked_open ▸ claim (coverage := lockedContext.steps.context.base.scope) kernel_rfl% locked_safe

/-! ## The racy counter loses an update -/

def racy : Surface.Graph := inputGraph% "increment_racy.json"
def racyContext : RefineContext := refine% "increment_racy.json" "two_threads"
/-- Last state first. -/
def racyTrace : List V := trace% "increment_racy.cert.json"

theorem racy_source : sources racy "two_threads" = .ok
    [(⟨2, 0⟩, ["increment_abstract", "main"], ["State", "as_abstract"], ["spock/specs/increment_abstract.spock",
      "spock/specs/increment_racy.spock", "spock/specs/increment_abstract.spock",
      "spock/specs/increment_abstract.spock"])] := kernel_rfl%

theorem racyBound : BoundR racy "two_threads" .finite racyContext.steps.context.base.scope racyContext :=
  ⟨kernel_rfl%, rfl⟩

theorem racy_fails : ViolationR racy "two_threads" .finite racyContext.steps.context.base.scope racyTrace
    (.step ⟨2, 0⟩) := violationR racyBound kernel_rfl%

theorem racy_open : pendingOf racy "two_threads" .finite (.refinementViolation racyTrace (.step ⟨2, 0⟩)) = [] :=
  kernel_rfl%

theorem racy_claim : Claim racy "two_threads" .finite .Full [] none [(⟨2, 0⟩, .selected)] []
    (.refinementViolation racyTrace (.step ⟨2, 0⟩)) :=
  racy_open ▸ claim (coverage := racyContext.steps.context.base.scope) kernel_rfl% racy_fails

/-- The state of `increment_racy.spock` in which both threads are done and `counter` is `n`, having read
`a` and `b`. -/
def bothDone (n a b : Int) : V :=
  .con 0 [.list [.con 0 [.int 1, .con 2 []], .con 0 [.int 2, .con 2 []]], .int n,
    .list [.con 0 [.int 1, .int a], .con 0 [.int 2, .int b]]]

/-- It takes five states, and ends with both threads done and a counter of 1. Both had read 0. -/
theorem racy_lost : racyTrace.length = 5 ∧ racyTrace.head? = some (bothDone 1 0 0) := by decide +kernel

theorem racy_never_safe {scope ks ps rs pending} :
    ¬ Claim racy "two_threads" .finite scope ks ps rs pending .safe := by
  intro h
  cases claim_exclusive h racy_claim

end F0.V11.RefineTargets
