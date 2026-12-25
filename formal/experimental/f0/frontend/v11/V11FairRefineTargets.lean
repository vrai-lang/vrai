import V11FairRefineQuote
import CanonicalQuote
import FairRefineStatementV11

/-!
# A fair refinement of the corpus

`par_reach.spock::mc`: Misra's reachability algorithm, run by two processes, refines the one that runs alone. The spec
asks for `weakly_fair(State::next)`, and the model has a weak fairness for each process. With its 393 states, its steps,
its map and this fairness, nothing of the model is left out.

`controls/fair_refine/run.py` compiles this beside the exported graph and what `V11FairRefineSearch` proposes.
-/

namespace F0.V11.FairRefineTargets
open FairRefineStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def par : Surface.Graph := inputGraph% "par_reach.json"
def reach : FairContext := fair% "par_reach.json" "mc"
def states : Tree := tree% "par_reach_mc.cert.json"
def fairly : FairProof := fairProof% "par_reach_mc.cert.json" "11.0"

theorem reachBound : BoundF par "mc" reach.program.scope reach := ⟨kernel_rfl%, rfl⟩

/-! ## What the source asks -/

/-- The one request, as the source writes it: the spec, and the map. -/
theorem reach_source : (match requests par "mc" with
    | .ok qs => qs.map fun q => (q.at_, q.pending.target.name.text, (fairSetting q.pending.target).isSome)
    | .error _ => []) =
      [(⟨11, 0⟩, "spock/specs/reachable.spock#main", true)] := kernel_rfl%

def p1 : V := .con 0 []
def p2 : V := .con 1 []

/-- One clause with a binder, and an instance of it for each of the two processes. -/
theorem reach_model : reach.model.instances = [⟨⟨10, 0⟩, false, ["p"], [p1]⟩, ⟨⟨10, 0⟩, false, ["p"], [p2]⟩] ∧
    reach.model.vacant = [] := ⟨kernel_rfl%, kernel_rfl%⟩

/-- The goal is the one weak clause of the spec. -/
def goals : List Instance := [⟨⟨2, 0⟩, false, [], []⟩]

theorem reach_standings : reach.standings = [(⟨11, 0⟩, .selected goals)] := kernel_rfl%

/-! ## The request holds -/

def request : FairRefined := match reach.judged with
  | f :: _ => f
  | [] => ⟨⟨⟨0, 0⟩, reach.model.table, 0, 0, 0, 0⟩, .none⟩

theorem starts : reach.program.starts.all states.has = true := kernel_rfl%
theorem body : Clean reach.program states states := (kernel_rfl% : clean reach.program states states = true)

/-- The 393 states of the certificate are the reachable ones, no more and no fewer. -/
theorem reach_states : ∀ v, Reached reach.program v ↔ states.Mem v :=
  exactly (xs := paths% "par_reach_mc.cert.json") starts body kernel_rfl% kernel_rfl%

theorem reach_count : states.count = 393 := kernel_rfl%

theorem first : opensAll reach.whole = true := kernel_rfl%
theorem steps : Refines reach.whole states states := (kernel_rfl% : Tree.every _ _ = true)
theorem here : reach.at_ ⟨11, 0⟩ = some request := kernel_rfl%
theorem closed : closes reach.temporal states fairly.ways = true := kernel_rfl%
theorem covers : fairly.covers states = true := kernel_rfl%
theorem stations : fairly.stations.toList.all (stationOk reach request) = true := kernel_rfl%
theorem images : fairly.images.toList.all (imageOk request) = true := kernel_rfl%
theorem dead : fairly.dead reach 0 request.goals.fairness.clauses fairly.graphs = true := kernel_rfl%

/-- Its starts, its steps, and `weakly_fair(State::next)` of the spec on every fair behavior. -/
theorem reach_holds : SafeF par "mc" reach.program.scope [⟨11, 0⟩] :=
  closedF reachBound ⟨kernel_rfl%, kernel_rfl%⟩ starts body first steps
    (provesF_of here closed covers stations images dead)

/-- The 393 states are only 8 states of the spec. So most steps of the model change nothing there, and are not
steps that its fairness asks for. -/
theorem reach_images : fairly.images.toList.length = 8 := kernel_rfl%

theorem reach_open : pendingOf par "mc" (.holds [] [⟨11, 0⟩]) = [] := kernel_rfl%

/-- The model has no property. -/
def unasked : TemporalContext := temporal% "par_reach.json" "mc"

theorem reach_safe : SafeT par "mc" reach.program.scope [] :=
  safeT_of_safeR (c := unasked) ⟨kernel_rfl%, kernel_rfl%⟩ (safeR_of_safeF reach_holds) (by simp)

/-- **Nothing is left out.** -/
theorem reach_claim : Claim par "mc" .Full [] none [(⟨11, 0⟩, .fair)]
    ⟨[(⟨11, 0⟩, .selected goals)], reach.model.instances, []⟩ [] [] (.holds [] [⟨11, 0⟩]) :=
  reach_open ▸ claim (coverage := reach.program.scope) kernel_rfl% ⟨reach_safe, reach_holds⟩

/-- So no fair behavior breaks the clause. -/
theorem reach_never {scope i l} : ¬ ViolationF par "mc" scope ⟨11, 0⟩ i l := exclusiveF reach_holds (by simp)

end F0.V11.FairRefineTargets
