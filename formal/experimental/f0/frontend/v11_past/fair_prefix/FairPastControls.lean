import FairPastQuote
import Controls
import CanonicalQuote
import Lean.Util.CollectAxioms

namespace FairPastStatementV11.Tests
open F0.V11

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def history : Surface.Graph := inputGraph% "history.json"
def normal : Input := fairPast% "history.json" "history_ok"
def skip : Input := fairPast% "history.json" "history_bad"

theorem normal_bound : readFair history "history_ok" = some normal := kernel_rfl%
theorem skip_bound : readFair history "history_bad" = some skip := kernel_rfl%

def s (n : Nat) : V := .con 0 [.int (Int.ofNat n)]
def three : Tree := .node (.node .leaf (s 0) .leaf) (s 1) (.node .leaf (s 2) .leaf)
def two : Tree := .node .leaf (s 0) (.node .leaf (s 2) .leaf)
def route : Map Way :=
  .node (.node .leaf (s 0) (.step 2 (s 1)) .leaf) (s 1) (.step 1 (s 2))
    (.node .leaf (s 2) (.loop ⟨[], s 2, []⟩) .leaf)
def ordered : Loop V := ⟨[s 0, s 1], s 2, []⟩
def fast : Loop V := ⟨[s 0], s 2, []⟩
def front := [s 0, s 2]
def remembered (i : Nat) := normal.root.memo normal.property.reads ordered.run i
def product : Histories :=
  .node (.node .leaf (s 0) [remembered 0] .leaf) (s 1) [remembered 1]
    (.node .leaf (s 2) [remembered 2] .leaf)

theorem history_ok : Claim history "history_ok" normal.request .holds :=
  positive_sound (all := three) (ways := route) (hs := product) normal_bound kernel_rfl%

theorem history_bad : Claim history "history_bad" skip.request (.refuted front 1 fast) :=
  negative_sound (all := two) skip_bound kernel_rfl%

theorem stale_prefix :
    replay skip [s 0, s 1] 1 fast = false ∧
    replay skip [s 0, s 0, s 2] 2 fast = false ∧
    replay skip front 0 fast = false ∧
    replay skip [s 0, s 2, s 2] 2 fast = false ∧
    replay skip front 1 ⟨[], s 0, [s 2]⟩ = false ∧
    replay normal front 1 fast = false ∧
    replay skip [s 0, s 0, s 2] 2 ⟨[s 0, s 0], s 2, []⟩ = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem missing :
    positive normal two route product = false ∧ positive normal three .leaf product = false ∧
    positive normal three route .leaf = false ∧
    normal.context.fairly ⟨[], s 0, []⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def linked : Surface.Graph := inputGraph% "bound.json"
def bound : Input := fairPast% "bound.json" "bound"

theorem linked_bound : readFair linked "bound" = some bound := kernel_rfl%
theorem linked_bad : Claim linked "bound" bound.request (.refuted front 1 fast) :=
  negative_sound (all := two) linked_bound kernel_rfl%

theorem fixed_instances :
    bound.request.name = "State::ordered" ∧
    bound.request.instances.map (·.strong) = [false, true] ∧
    bound.request.instances.map (·.values) = [[], [.int 2]] ∧
    bound.request.place.index = 0 :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem broken_import : readFair { linked with files := linked.files.take 1 } "bound" = none :=
  kernel_rfl%

def stale (r : Request) : Prop := ∀ out, ¬ Claim linked "bound" r out

theorem stale_of_ne {r : Request} (different : bound.request ≠ r) : stale r :=
  fun _ h => different (request_unique linked_bad h)

theorem stale_source :
    stale { bound.request with place := ⟨bound.request.place.position, 1⟩ } ∧
    stale { bound.request with instances := bound.request.instances.reverse } ∧
    stale { bound.request with instances := bound.request.instances.map fun i => { i with strong := false } } ∧
    stale { bound.request with instances := bound.request.instances.map fun i =>
      { i with values := i.values.map fun _ => .int 1 } } := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply stale_of_ne <;> decide +kernel

section
open F0.V11.PastPrefixControls

/-- A clean failure at the cut with two different continuations. The second
visits the unsafe state only in the suffix, before reaching the same loop. -/
def alarmInput (target : V) : Input :=
  let p : Past Nat := .not (.once (.atom 0))
  let table : Prog := ⟨[.op .eq [.var 0, .lit target]], [], []⟩
  let fair : Expansion := ⟨fixture.fairness.table, 0, [⟨0,0⟩], [⟨⟨0,0⟩, false, [], []⟩]⟩
  ⟨fixture, fair, "avoids", ⟨⟨1,0⟩, table, .always p⟩, p⟩

theorem suffix_fault :
    replay (alarmInput finished) [initial, finished] 1 ⟨[initial], finished, []⟩ = true ∧
    replay (alarmInput finished) [initial, finished] 1 ⟨[initial, finished, alarm], finished, []⟩ = false ∧
    replay (alarmInput trapped) [initial, trapped] 1 ⟨[initial], trapped, []⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def intermittent : Fairness :=
  ⟨⟨[], [.require (.op .eq [.var 0, .lit finished]) (.ret (.lit trapped))], []⟩,
    [⟨false, 0⟩, ⟨true, 0⟩]⟩

theorem intermittent_enabled :
    intermittent.kept ⟨[], finished, [alarm]⟩ ⟨false, 0⟩ = true ∧
    intermittent.kept ⟨[], finished, [alarm]⟩ ⟨true, 0⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%⟩
end

open Lean in
run_cmd do
  for root in [``source, ``exclusive, ``request_unique, ``complete_sound, ``history_iff,
      ``positive_sound, ``negative_sound, ``Refutes.splice_at, ``history_ok, ``history_bad,
      ``stale_prefix, ``missing, ``linked_bad, ``fixed_instances, ``broken_import, ``stale_source,
      ``suffix_fault, ``intermittent_enabled] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end FairPastStatementV11.Tests
