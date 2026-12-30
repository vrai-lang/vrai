import HitChain
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.HitChain.Controls

set_option Elab.async false
set_option maxRecDepth 65536

-- Typed shapes from ci/language_pairs/first/{field,ladder}.spock.
-- State(n, Meter(value)). These fixtures supply readers, without loading source.
def state (n : Int) : V := .con 0 [.int n, .con 0 [.int n]]
def initial := state 0
def one := state 1
def two := state 2

def meter (n : Int) : GoalReader
  | .con 0 [_, .con 0 [.int x]], none => .ok (decide (x = n))
  | _, _ => .fault

def ready := meter 1
def full := meter 2

def model (step : Act) : Program :=
  ⟨.full, ⟨[], [step], []⟩, 0, [], .tuple [.int, .tuple [.int]], false, false, none, [initial]⟩

def here (v : V) : Core := .op .eq [.var 0, .lit v]
def go (v : V) : Act := .ret (.lit v)
def fieldModel := model (.ite (here initial) (go one) (go initial))
def ladder := model (.ite (here initial) (go one) (.ite (here one) (go two) (go initial)))

def run012 := [initial, one, two]
def goals := [ready, full]
def firstHit : Hit := ⟨1, 1, none⟩
def both : List Hit := [firstHit, ⟨1, 2, none⟩]

/-- Each read uses its own input. The first predicate has ceased to hold by the last hit. -/
theorem ladder_hits :
    check fieldModel [ready] [initial, one] [firstHit] = .ok true ∧
    check ladder goals run012 both = .ok true ∧ ready two none = .ok false := by
  decide +kernel

/-- Positional binding. Neither reordering goals nor skipping a false first read is allowed. -/
theorem fixed_order :
    check ladder [full, ready] run012 both = .ok false ∧
    check ladder [full, full] run012 both = .ok false ∧
    check ladder [ready, ready] run012 both = .ok false := by
  decide +kernel

/-- The full hit alone fits the run when rebased to init. It cannot skip the first goal.
Even when both readers agree at the endpoint, one record cannot fill two slots. -/
theorem omitted_first :
    check ladder [full] run012 [⟨2, 2, none⟩] = .ok true ∧
    check ladder goals run012 [⟨2, 2, none⟩] = .ok false ∧
    check ladder [full, full] run012 [⟨2, 2, none⟩] = .ok false := by
  decide +kernel

/-- Nonempty, exact arity. The CAP=1 seed is a complete field witness only.
No unused record, even a zero-depth one, may trail the last goal. -/
theorem complete_ladder :
    check ladder [] [initial] [] = .ok false ∧
    check fieldModel goals [initial, one] [firstHit] = .ok false ∧
    check fieldModel [ready] [initial, one] [firstHit, ⟨0, 1, none⟩] = .ok false := by
  decide +kernel

/-- Absolute offsets must equal accumulated depths. The first two changes leave
the real depths intact. The third leaves the absolute offsets intact. -/
theorem offsets :
    check ladder goals run012 [⟨1, 0, none⟩, ⟨1, 2, none⟩] = .ok false ∧
    check ladder goals run012 [firstHit, ⟨1, 1, none⟩] = .ok false ∧
    check ladder goals run012 [firstHit, ⟨0, 2, none⟩] = .ok false := by
  decide +kernel

/-- An in-bounds hit must end the witness. No ignored real suffix or missing state. -/
theorem endpoint :
    check ladder [ready] run012 [firstHit] = .ok false ∧
    check ladder goals [initial, one] both = .ok false := by
  decide +kernel

def forked := model (.ite (here initial) (.arms [go one, go two]) (.ret (.var 0)))

/-- The joining edge is mandatory even when each endpoint is independently reachable. -/
theorem exclusive_branches :
    check forked [ready] [initial, one] [firstHit] = .ok true ∧
    check forked [full] [initial, two] [firstHit] = .ok true ∧
    check forked goals run012 both = .ok false := by
  decide +kernel

/-- Check the first edge too. The destination is reachable only via the omitted state. -/
theorem illegal_edge :
    check ladder [full] [initial, two] [firstHit] = .ok false := by
  decide +kernel

/-- Membership in starts. A legal suffix from a reachable seed is insufficient. -/
theorem wrong_start :
    check ladder goals [one, two] [⟨0, 0, none⟩, firstHit] = .ok false := by
  decide +kernel

/-- Real self-edges consume inputs, observations do not. The identical repeated
state sequence works only for the program with that self-edge. -/
theorem repeats :
    check forked [ready, ready] [initial, one, one] both = .ok true ∧
    check ladder [ready, ready] [initial, one, one] both = .ok false ∧
    check ladder [ready, ready] [initial, one] [firstHit, ⟨0, 1, none⟩] = .ok true ∧
    check ladder [meter 0, meter 0] [initial] [⟨0, 0, none⟩, ⟨0, 0, none⟩] = .ok true := by
  decide +kernel

def keyed : GoalReader
  | v, some (.bool true) => ready v none
  | _, _ => .ok false

/-- Forward the recorded key unchanged, including absence. -/
theorem exact_key :
    check ladder [keyed] [initial, one] [⟨1, 1, some (.bool true)⟩] = .ok true ∧
    check ladder [keyed] [initial, one] [⟨1, 1, some (.bool false)⟩] = .ok false ∧
    check ladder [keyed] [initial, one] [firstHit] = .ok false := by
  decide +kernel

/-- Propagate faults and gaps through a successful prefix, separately from a miss. -/
theorem query_errors :
    check ladder goals run012 [firstHit, ⟨1, 2, some one⟩] = .fault ∧
    check ladder [ready, fun _ _ => .gap .fuel] run012 both = .gap .fuel ∧
    check ladder [ready, meter 3] run012 both = .ok false := by
  decide +kernel

def withInvariant (body : Core) : Program :=
  { ladder with prog := { ladder.prog with funcs := [body] }, invariants := [0] }

/-- Cleanliness at intermediate and final states, independently of real edges and hits. -/
theorem clean_required :
    check (withInvariant (.ite (here one) (.lit (.bool false)) (.lit (.bool true))))
      goals run012 both = .ok false ∧
    check (withInvariant (.ite (here two) (.lit (.bool false)) (.lit (.bool true))))
      goals run012 both = .ok false := by
  decide +kernel

/-- A diagnostic fault on the last state cannot be reported as a false predicate. -/
theorem state_fault :
    check (withInvariant (.ite (here two) (.op .head [.lit (.list [])]) (.lit (.bool true))))
      goals run012 both = .fault := by
  decide +kernel

open Lean in
run_cmd do
  for root in [``withEdges_sound, ``walk_sound, ``andThenOk_sound, ``observe_sound,
      ``check_sound, ``ladder_hits, ``fixed_order, ``omitted_first, ``complete_ladder,
      ``offsets, ``endpoint, ``exclusive_branches, ``illegal_edge, ``wrong_start,
      ``repeats, ``exact_key, ``query_errors, ``clean_required, ``state_fault] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.HitChain.Controls
