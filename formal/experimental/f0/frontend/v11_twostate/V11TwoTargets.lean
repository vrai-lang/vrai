import V11TwoQuote
import CanonicalQuote
import TwoStatementV11

/-!
# The hour clock

`spock/specs/hour_clock.spock::live`, Lamport's LiveHourClock, with its file unchanged:

- `always_tick`: `always(eventually(..))` of a predicate of a step;
- `all_times`: `all n in 1..=12 { always(eventually(..)) }`.

`TemporalStatementV11` calls both unsupported. `run.py` compiles this beside the exported graph and what `V11TwoSearch`
proposes. The kernel checks the reading, the list of the reachable states, and for each property the product of the
states with its formula, stutters included.
-/

namespace F0.V11.TwoTargets
open TwoStatementV11
set_option Elab.async false
set_option maxRecDepth 65536

/-- What `answers` says of every property. -/
def askedOf (g : Surface.Graph) (m : String) : List (Occurrence × AskedT) :=
  match answers g m with
  | .ok (_, as) => as.map (·.brief)
  | .error _ => []

/-- The paths of each entry of `properties`, as the source has them. -/
def written (g : Surface.Graph) (m : String) : Except String (List (Occurrence × List String)) :=
  match prepare g m with
  | .error e => .error e
  | .ok (plan, _) => (queries plan).map (·.map fun q => (q.at_, match q.written with
    | .mk (.path p) _ => p.segments.map (·.text)
    | _ => []))

/-- Each judged property with its formula, and for each of its predicates the values of the binders and the answer
on a stutter. -/
def reads (c : TwoContext) : List (Occurrence × Form Nat × List (List V × Option Bool)) :=
  c.judged.map fun j => (j.at_, j.form, j.atoms.map fun a => (a.values, a.still))

def clock : Surface.Graph := inputGraph% "hour_clock.json"
def live : TwoContext := two% "hour_clock.json" "live"
def hours : Tree := tree% "hour_clock_live.cert.json"
def tickProof : List Proof := proofs% "hour_clock_live.cert.json" "3.0"
def timesProof : List Proof := proofs% "hour_clock_live.cert.json" "3.1"

theorem live_bound : BoundTwo clock "live" live.base.scope live := ⟨kernel_rfl%, rfl⟩

theorem live_source : written clock "live" = .ok [(⟨3, 0⟩, ["State", "always_tick"]), (⟨3, 1⟩, ["State", "all_times"])] :=
  kernel_rfl%

/-- The older statement has no meaning for either. -/
theorem live_older : (askedOf clock "live").map (fun x => (x.1, x.2.judged)) = [(⟨3, 0⟩, false), (⟨3, 1⟩, false)] :=
  kernel_rfl%

/-- `[]<><<tick>>`, whose stutter is no tick, and twelve `[]<>(hr = n)`, one for each hour in order. -/
theorem live_reads : reads live =
    [(⟨3, 0⟩, .always (.eventually (.atom 0)), [([], some false)]),
     (⟨3, 1⟩, (List.range 11).foldl (fun f i => .and f (.always (.eventually (.atom (i + 1)))))
        (.always (.eventually (.atom 0))),
      (List.range 12).map fun i => ([.int (i + 1)], none))] := kernel_rfl%

/-- The twelve hours are the reachable states, no more and no fewer. -/
theorem live_states : ∀ v, Reached live.base v ↔ hours.Mem v :=
  exactly (xs := paths% "hour_clock_live.cert.json") kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% kernel_rfl%

theorem live_safe : SafeT clock "live" live.base.scope [] :=
  have b := boundT_of_boundTwo live_bound
  (safeT_nil b).mpr (closedR (all := hours) (boundR_of_boundT b) ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))

theorem live_times : SafeTwo clock "live" live.base.scope [] [⟨3, 1⟩] :=
  holdsTwo (all := hours) (p := timesProof) live_bound (safeTwo_nil live_bound live_safe) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%

theorem live_holds : SafeTwo clock "live" live.base.scope [] [⟨3, 0⟩, ⟨3, 1⟩] :=
  holdsTwo (all := hours) (p := tickProof) live_bound live_times kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%

theorem live_open : pendingOf clock "live" (.holds [] [⟨3, 0⟩, ⟨3, 1⟩]) = [] := kernel_rfl%

/-- Nothing is left out. -/
theorem live_claim : Claim clock "live" .Full [] none [] [] (askedOf clock "live") [⟨3, 0⟩, ⟨3, 1⟩]
    (.holds [] [⟨3, 0⟩, ⟨3, 1⟩]) :=
  live_open ▸ claim (coverage := live.base.scope) kernel_rfl% live_holds

end F0.V11.TwoTargets
