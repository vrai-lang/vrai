import V11TemporalQuote
import CanonicalQuote
import TemporalStatementV11

/-!
# Temporal properties of the corpus

- `tide_ferry.spock::windows_missed`: the ferry need not depart. The tide opens and closes the channel forever, and
  the weak fairness of `sail` allows it.
- `tide_ferry.spock::recurring_windows`: with strong fairness it must.
- `consensus.spock::live`: a value is chosen, by the same check.

`controls/temporal/run.py` compiles this beside the exported graphs and what `V11TemporalSearch` proposes.
-/

namespace F0.V11.TemporalTargets
open TemporalStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

/-- What a context says of its source: each judged property with its formula, and each clause with the function
that it runs. The numbers are places in the tables, and `attachedT` ties those to the names. -/
def reads (c : TemporalContext) : List (Occurrence × Form Nat) × List Clause :=
  (c.judged.map fun j => (j.at_, j.form), c.fairness.clauses)

/-- The paths of each entry of `properties`, as the source has them. -/
def written (g : Surface.Graph) (m : String) : Except String (List (Occurrence × List String)) :=
  match prepare g m with
  | .error e => .error e
  | .ok (plan, _) => (queries plan).map (·.map fun q => (q.at_, match q.written with
    | .mk (.path p) _ => p.segments.map (·.text)
    | _ => []))

/-! ## The tide ferry -/

def tide : Surface.Graph := inputGraph% "tide_ferry.json"

def closed : V := .con 0 [.con 0 []]
def opened : V := .con 0 [.con 1 []]
def across : V := .con 0 [.con 2 []]

def ferry : Tree := .node (.node .leaf closed .leaf) opened (.node .leaf across .leaf)

/-! ### The windows are missed -/

def missed : TemporalContext := temporal% "tide_ferry.json" "windows_missed"

theorem missedBound : BoundT tide "windows_missed" missed.base.scope missed := ⟨kernel_rfl%, rfl⟩

theorem missed_source : written tide "windows_missed" = .ok [(⟨3, 0⟩, ["State", "eventually_across"])] :=
  kernel_rfl%

/-- One property, `eventually(..)`, and two weak clauses, each with its own action. -/
theorem missed_reads : reads missed = ([(⟨3, 0⟩, .eventually (.atom 0))], [⟨false, 1⟩, ⟨false, 2⟩]) := kernel_rfl%

/-- Closed, Open, and back to the first state. -/
def tides : Loop V := ⟨[], closed, [opened]⟩

theorem tides_trace : Loop.of [closed, opened] (.back 0) = some tides := rfl

theorem missed_fails : ViolationT tide "windows_missed" missed.base.scope ⟨3, 0⟩ tides :=
  violationT missedBound kernel_rfl%

theorem missed_open : pendingOf tide "windows_missed" (.refuted ⟨3, 0⟩ tides) = [] := kernel_rfl%

/-- The claim decides the property and the fairness. `expect` is not judged, and stays. -/
theorem missed_claim : Claim tide "windows_missed" (.Projected ("expect", 5) []) [] none [] []
    [(⟨3, 0⟩, .selected [.live])] (.refuted ⟨3, 0⟩ tides) :=
  missed_open ▸ claim (coverage := missed.base.scope) kernel_rfl% missed_fails

/-- So no claim says that the property holds. -/
theorem missed_never {scope ks ps rs pending asked hs} (mem : ⟨3, 0⟩ ∈ hs) :
    ¬ Claim tide "windows_missed" scope ks ps rs pending asked (.holds hs) :=
  fun h => claim_exclusive h mem missed_claim

/-- The states of the model are safe. That claim leaves out all three settings. -/
theorem missed_safe : SafeR tide "windows_missed" .finite missed.base.scope :=
  closedR (all := ferry) (boundR_of_boundT missedBound) ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

theorem missed_states : Claim tide "windows_missed" (.Projected ("fairness", 2) [("properties", 3), ("expect", 5)])
    [] none [] (pendingOf tide "windows_missed" (.states .safe)) [(⟨3, 0⟩, .selected [.live])] (.states .safe) :=
  claim (coverage := missed.base.scope) kernel_rfl% missed_safe

/-! ### The windows recur -/

def recurring : TemporalContext := temporal% "tide_ferry.json" "recurring_windows"
def recurringProof : Proof := proof% "tide_ferry_recurring_windows.cert.json" "3.0"

theorem recurringBound : BoundT tide "recurring_windows" recurring.base.scope recurring := ⟨kernel_rfl%, rfl⟩

theorem recurring_source : written tide "recurring_windows" = .ok [(⟨3, 0⟩, ["State", "eventually_across"])] :=
  kernel_rfl%

theorem recurring_reads :
    reads recurring = ([(⟨3, 0⟩, .eventually (.atom 0))], [⟨false, 1⟩, ⟨true, 2⟩]) := kernel_rfl%

/-- The three states are the reachable ones, no more and no fewer. -/
theorem recurring_states : ∀ v, Reached recurring.base v ↔ ferry.Mem v :=
  exactly (xs := paths% "tide_ferry_recurring_windows.cert.json") kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% kernel_rfl%

/-- The ferry goes across on every fair behavior, and one goes on from every state. -/
theorem recurring_holds : SafeT tide "recurring_windows" recurring.base.scope [⟨3, 0⟩] :=
  closedT (all := ferry) (p := recurringProof) recurringBound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%

theorem recurring_open : pendingOf tide "recurring_windows" (.holds [⟨3, 0⟩]) = [] := kernel_rfl%

/-- Nothing is left out. -/
theorem recurring_claim : Claim tide "recurring_windows" .Full [] none [] [] [(⟨3, 0⟩, .selected [.live])]
    (.holds [⟨3, 0⟩]) :=
  recurring_open ▸ claim (coverage := recurring.base.scope) kernel_rfl% recurring_holds

theorem recurring_never {scope l} : ¬ ViolationT tide "recurring_windows" scope ⟨3, 0⟩ l :=
  exclusiveT recurring_holds (by simp)

/-! ## Consensus -/

def consensus : Surface.Graph := inputGraph% "consensus.json"
def live : TemporalContext := temporal% "consensus.json" "live"
def liveStates : Tree := tree% "consensus_live.cert.json"
def liveProof : Proof := proof% "consensus_live.cert.json" "5.0"

theorem liveBound : BoundT consensus "live" live.base.scope live := ⟨kernel_rfl%, rfl⟩

theorem live_source : written consensus "live" = .ok [(⟨5, 0⟩, ["State", "success"])] := kernel_rfl%

theorem live_reads : (reads live).1.map (·.2.part) = [.live] ∧ (reads live).2.map (·.strong) = [false] :=
  ⟨kernel_rfl%, kernel_rfl%⟩

theorem live_states : ∀ v, Reached live.base v ↔ liveStates.Mem v :=
  exactly (xs := paths% "consensus_live.cert.json") kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% kernel_rfl%

theorem live_holds : SafeT consensus "live" live.base.scope [⟨5, 0⟩] :=
  closedT (all := liveStates) (p := liveProof) liveBound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%) kernel_rfl%

theorem live_open : pendingOf consensus "live" (.holds [⟨5, 0⟩]) = [] := kernel_rfl%

theorem live_claim : Claim consensus "live" .Full [] none [] [] [(⟨5, 0⟩, .selected [.live])] (.holds [⟨5, 0⟩]) :=
  live_open ▸ claim (coverage := live.base.scope) kernel_rfl% live_holds

end F0.V11.TemporalTargets
