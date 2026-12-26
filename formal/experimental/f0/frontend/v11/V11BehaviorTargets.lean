import V11BehaviorQuote
import V11BehaviorAgree
import CanonicalQuote
import BehaviorStatementV11

/-!
# Properties of the corpus under a fairness with binders

- `prisoner.spock`: each of the four models announces at last, if the warden takes every prisoner again and again
  (`all p: Prisoner { weakly_fair(..) }`).
- `prisoners.spock::four`: the counter is done at last, with a clause of its own and one for each other prisoner.

With these, every setting of the five models is covered, `properties` and `fairness` too.

- `tide_ferry.spock`, `consensus.spock::live` and `par_reach.spock::mc`, which the two older readers judged, have the
  same verdicts here, by one reader. `V11BehaviorAgree` gives the older theorems back.

`controls/behavior/run.py` compiles this beside the exported graphs and what `V11BehaviorSearch` proposes.
-/

namespace F0.V11.BehaviorTargets
open BehaviorStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The paths of each entry of `properties`, as the source has them. -/
def written (g : Surface.Graph) (m : String) : Except String (List (Occurrence × List String)) :=
  match prepare g m with
  | .error e => .error e
  | .ok (plan, _) => (queries plan).map (·.map fun q => (q.at_, match q.written with
    | .mk (.path p) _ => p.segments.map (·.text)
    | _ => []))

/-! ## The prisoners and one light -/

def prisoner : Surface.Graph := inputGraph% "prisoner.json"

def alice : V := .con 0 []
def bob : V := .con 1 []
def eve : V := .con 2 []

/-- What a claim lists: one property, one clause, and an instance of it for each of the prisoners. -/
def fairly (ps : List V) : Lists := {
  asked := [(⟨5, 0⟩, .selected [.live])], owed := [], vacant := [], views := []
  model := ps.map fun p => ⟨⟨6, 0⟩, false, ["p"], [p]⟩ }

theorem prisoner_source : ["solo", "solo_light_unknown", "three", "three_light_unknown"].map (written prisoner) =
    List.replicate 4 (.ok [(⟨5, 0⟩, ["State", "terminating"])]) := kernel_rfl%

/-! ### `solo`: 2 states -/

def solo : BehaviorContext := behavior% "prisoner.json" "solo"
def soloStates : Tree := tree% "prisoner_solo.cert.json"
def soloProof : Proof := proof% "prisoner_solo.cert.json" "5.0"

theorem soloBound : BoundB prisoner "solo" solo.program.scope solo := ⟨kernel_rfl%, rfl⟩
theorem solo_starts : solo.program.starts.all soloStates.has = true := kernel_rfl%
theorem solo_body : Clean solo.program soloStates soloStates :=
  (kernel_rfl% : clean solo.program soloStates soloStates = true)

/-- The states of the certificate are the reachable ones, no more and no fewer. -/
theorem solo_states : (∀ v, Reached solo.program v ↔ soloStates.Mem v) ∧ soloStates.count = 2 :=
  ⟨exactly (xs := paths% "prisoner_solo.cert.json") solo_starts solo_body kernel_rfl% kernel_rfl%, kernel_rfl%⟩

theorem solo_holds : SafeB prisoner "solo" solo.program.scope [⟨5, 0⟩] [] :=
  propertyB (p := soloProof) soloBound
    (closedB soloBound ⟨rfl, rfl⟩ solo_starts solo_body kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%)).1 solo_starts solo_body kernel_rfl%

theorem solo_claim : Claim prisoner "solo" .Full [] none [] (fairly [alice]) [] (.holds [⟨5, 0⟩] []) :=
  (kernel_rfl% : pendingOf prisoner "solo" (.holds [⟨5, 0⟩] []) = []) ▸
    claim (coverage := solo.program.scope) kernel_rfl% solo_holds

theorem solo_never {scope l} : ¬ ViolationB prisoner "solo" scope ⟨5, 0⟩ l := exclusiveB solo_holds (by simp)

/-! ### `solo_light_unknown`: 4 states -/

def soloUnknown : BehaviorContext := behavior% "prisoner.json" "solo_light_unknown"
def soloUnknownStates : Tree := tree% "prisoner_solo_light_unknown.cert.json"
def soloUnknownProof : Proof := proof% "prisoner_solo_light_unknown.cert.json" "5.0"

theorem soloUnknownBound : BoundB prisoner "solo_light_unknown" soloUnknown.program.scope soloUnknown :=
  ⟨kernel_rfl%, rfl⟩
theorem soloUnknown_starts : soloUnknown.program.starts.all soloUnknownStates.has = true := kernel_rfl%
theorem soloUnknown_body : Clean soloUnknown.program soloUnknownStates soloUnknownStates :=
  (kernel_rfl% : clean soloUnknown.program soloUnknownStates soloUnknownStates = true)

/-- The states of the certificate are the reachable ones, no more and no fewer. -/
theorem soloUnknown_states : (∀ v, Reached soloUnknown.program v ↔ soloUnknownStates.Mem v) ∧
    soloUnknownStates.count = 4 :=
  ⟨exactly (xs := paths% "prisoner_solo_light_unknown.cert.json") soloUnknown_starts soloUnknown_body
    kernel_rfl% kernel_rfl%, kernel_rfl%⟩

theorem soloUnknown_holds : SafeB prisoner "solo_light_unknown" soloUnknown.program.scope [⟨5, 0⟩] [] :=
  propertyB (p := soloUnknownProof) soloUnknownBound
    (closedB soloUnknownBound ⟨rfl, rfl⟩ soloUnknown_starts soloUnknown_body kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%)).1 soloUnknown_starts soloUnknown_body kernel_rfl%

theorem soloUnknown_claim : Claim prisoner "solo_light_unknown" .Full [] none [] (fairly [alice]) []
    (.holds [⟨5, 0⟩] []) :=
  (kernel_rfl% : pendingOf prisoner "solo_light_unknown" (.holds [⟨5, 0⟩] []) = []) ▸
    claim (coverage := soloUnknown.program.scope) kernel_rfl% soloUnknown_holds

theorem soloUnknown_never {scope l} : ¬ ViolationB prisoner "solo_light_unknown" scope ⟨5, 0⟩ l :=
  exclusiveB soloUnknown_holds (by simp)

/-! ### `three`: 16 states -/

def three : BehaviorContext := behavior% "prisoner.json" "three"
def threeStates : Tree := tree% "prisoner_three.cert.json"
def threeProof : Proof := proof% "prisoner_three.cert.json" "5.0"

theorem threeBound : BoundB prisoner "three" three.program.scope three := ⟨kernel_rfl%, rfl⟩
theorem three_starts : three.program.starts.all threeStates.has = true := kernel_rfl%
theorem three_body : Clean three.program threeStates threeStates :=
  (kernel_rfl% : clean three.program threeStates threeStates = true)

/-- The states of the certificate are the reachable ones, no more and no fewer. -/
theorem three_states : (∀ v, Reached three.program v ↔ threeStates.Mem v) ∧ threeStates.count = 16 :=
  ⟨exactly (xs := paths% "prisoner_three.cert.json") three_starts three_body kernel_rfl% kernel_rfl%, kernel_rfl%⟩

theorem three_holds : SafeB prisoner "three" three.program.scope [⟨5, 0⟩] [] :=
  propertyB (p := threeProof) threeBound
    (closedB threeBound ⟨rfl, rfl⟩ three_starts three_body kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%)).1 three_starts three_body kernel_rfl%

theorem three_claim : Claim prisoner "three" .Full [] none [] (fairly [alice, bob, eve]) [] (.holds [⟨5, 0⟩] []) :=
  (kernel_rfl% : pendingOf prisoner "three" (.holds [⟨5, 0⟩] []) = []) ▸
    claim (coverage := three.program.scope) kernel_rfl% three_holds

theorem three_never {scope l} : ¬ ViolationB prisoner "three" scope ⟨5, 0⟩ l := exclusiveB three_holds (by simp)

/-! ### `three_light_unknown`: 62 states -/

def threeUnknown : BehaviorContext := behavior% "prisoner.json" "three_light_unknown"
def threeUnknownStates : Tree := tree% "prisoner_three_light_unknown.cert.json"
def threeUnknownProof : Proof := proof% "prisoner_three_light_unknown.cert.json" "5.0"

theorem threeUnknownBound : BoundB prisoner "three_light_unknown" threeUnknown.program.scope threeUnknown :=
  ⟨kernel_rfl%, rfl⟩
theorem threeUnknown_starts : threeUnknown.program.starts.all threeUnknownStates.has = true := kernel_rfl%
theorem threeUnknown_body : Clean threeUnknown.program threeUnknownStates threeUnknownStates :=
  (kernel_rfl% : clean threeUnknown.program threeUnknownStates threeUnknownStates = true)

/-- The states of the certificate are the reachable ones, no more and no fewer. -/
theorem threeUnknown_states : (∀ v, Reached threeUnknown.program v ↔ threeUnknownStates.Mem v) ∧
    threeUnknownStates.count = 62 :=
  ⟨exactly (xs := paths% "prisoner_three_light_unknown.cert.json") threeUnknown_starts threeUnknown_body
    kernel_rfl% kernel_rfl%, kernel_rfl%⟩

theorem threeUnknown_holds : SafeB prisoner "three_light_unknown" threeUnknown.program.scope [⟨5, 0⟩] [] :=
  propertyB (p := threeUnknownProof) threeUnknownBound
    (closedB threeUnknownBound ⟨rfl, rfl⟩ threeUnknown_starts threeUnknown_body kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%)).1 threeUnknown_starts threeUnknown_body kernel_rfl%

theorem threeUnknown_claim : Claim prisoner "three_light_unknown" .Full [] none [] (fairly [alice, bob, eve]) []
    (.holds [⟨5, 0⟩] []) :=
  (kernel_rfl% : pendingOf prisoner "three_light_unknown" (.holds [⟨5, 0⟩] []) = []) ▸
    claim (coverage := threeUnknown.program.scope) kernel_rfl% threeUnknown_holds

theorem threeUnknown_never {scope l} : ¬ ViolationB prisoner "three_light_unknown" scope ⟨5, 0⟩ l :=
  exclusiveB threeUnknown_holds (by simp)

/-! ### Changed certificates -/

/-- One truth value of the first node is turned. -/
def turned : Nodes → Nodes
  | .leaf => .leaf
  | .node .leaf v ((b :: bs, n) :: rows) r => .node .leaf v (((!b) :: bs, n) :: rows) r
  | .node l v rows r => .node (turned l) v rows r

/-- The second arc goes back to its own source. -/
def bent : List Arc → List Arc
  | a :: b :: arcs => a :: { b with dst := b.src } :: arcs
  | arcs => arcs

/-- **A changed valuation, a forged back edge, an arc or a way that is missing, and an empty claim are no proofs.**
Nor is the proof of another model, or one for another property. -/
theorem three_forged : proves three.temporal ⟨5, 0⟩ threeStates threeProof = true ∧
    proves three.temporal ⟨5, 0⟩ threeStates { threeProof with nodes := turned threeProof.nodes } = false ∧
    proves three.temporal ⟨5, 0⟩ threeStates { threeProof with arcs := bent threeProof.arcs } = false ∧
    proves three.temporal ⟨5, 0⟩ threeStates { threeProof with arcs := threeProof.arcs.drop 1 } = false ∧
    proves three.temporal ⟨5, 0⟩ threeStates { threeProof with ways := .leaf } = false ∧
    proves three.temporal ⟨5, 0⟩ threeStates { threeProof with empty := .done } = false ∧
    proves three.temporal ⟨5, 0⟩ threeStates soloProof = false ∧
    proves three.temporal ⟨5, 1⟩ threeStates threeProof = false := by decide +kernel

/-- **A clause less is another model.** With the instance of one prisoner dropped, the same certificate is no proof,
and the context is not what the source reads as. -/
def dropped : BehaviorContext := { three with model := { three.model with expansion :=
  { three.model.expansion with instances := three.model.expansion.instances.drop 1 } } }

theorem three_dropped : proves dropped.temporal ⟨5, 0⟩ threeStates threeProof = false ∧
    ∀ scope, ¬ BoundB prisoner "three" scope dropped := by
  refine ⟨kernel_rfl%, fun scope h => ?_⟩
  have same := congrArg (·.model.expansion.instances.length) (Except.ok.inj (threeBound.1.symm.trans h.1))
  exact absurd same (by decide +kernel)

/-- No claim says less than all of it, or hides an instance. -/
theorem three_scopes : (describes prisoner "three" .Full [] none [] (fairly [alice, bob, eve]) three.program.scope
      (.holds [⟨5, 0⟩] [])) = true ∧
    (describes prisoner "three" .Full [] none [] (fairly [alice, bob]) three.program.scope (.holds [⟨5, 0⟩] []))
        = false ∧
    (describes prisoner "three" .Full [] none [] (fairly [alice, bob, eve]) three.program.scope (.holds [] []))
        = false ∧
    (describes prisoner "three" (.Projected ("properties", 5) [("fairness", 6)]) [] none [] (fairly [alice, bob, eve])
      three.program.scope (.holds [] [])) = true := by decide +kernel

/-! ## The prisoners and two switches -/

def prisoners : Surface.Graph := inputGraph% "prisoners.json"
def four : BehaviorContext := behavior% "prisoners.json" "four"
def fourStates : Tree := tree% "prisoners_four.cert.json"
def fourProof : Proof := proof% "prisoners_four.cert.json" "6.0"

theorem four_source : written prisoners "four" = .ok [(⟨6, 0⟩, ["State", "liveness"])] := kernel_rfl%

theorem fourBound : BoundB prisoners "four" four.program.scope four := ⟨kernel_rfl%, rfl⟩
theorem four_starts : four.program.starts.all fourStates.has = true := kernel_rfl%
theorem four_body : Clean four.program fourStates fourStates :=
  (kernel_rfl% : clean four.program fourStates fourStates = true)

/-- The 214 states of the certificate are the reachable ones, no more and no fewer. -/
theorem four_states : (∀ v, Reached four.program v ↔ fourStates.Mem v) ∧ fourStates.count = 214 :=
  ⟨exactly (xs := paths% "prisoners_four.cert.json") four_starts four_body kernel_rfl% kernel_rfl%, kernel_rfl%⟩

/-- The counter's own clause, and one for each of the other three. -/
def fourLists : Lists := {
  asked := [(⟨6, 0⟩, .selected [.live])], owed := [], vacant := [], views := []
  model := ⟨⟨7, 0⟩, false, [], []⟩ :: [bob, eve, .con 3 []].map fun i => ⟨⟨7, 1⟩, false, ["i"], [i]⟩ }

theorem four_holds : SafeB prisoners "four" four.program.scope [⟨6, 0⟩] [] :=
  propertyB (p := fourProof) fourBound
    (closedB fourBound ⟨rfl, rfl⟩ four_starts four_body kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)).1
    four_starts four_body kernel_rfl%

theorem four_claim : Claim prisoners "four" .Full [] none [] fourLists [] (.holds [⟨6, 0⟩] []) :=
  (kernel_rfl% : pendingOf prisoners "four" (.holds [⟨6, 0⟩] []) = []) ▸
    claim (coverage := four.program.scope) kernel_rfl% four_holds

theorem four_never {scope l} : ¬ ViolationB prisoners "four" scope ⟨6, 0⟩ l := exclusiveB four_holds (by simp)

/-! ## What the reader of the properties judged -/

def tide : Surface.Graph := inputGraph% "tide_ferry.json"
def consensus : Surface.Graph := inputGraph% "consensus.json"

def closed : V := .con 0 [.con 0 []]
def opened : V := .con 0 [.con 1 []]
def across : V := .con 0 [.con 2 []]
def ferry : Tree := .node (.node .leaf closed .leaf) opened (.node .leaf across .leaf)

/-- Closed, Open, and back to the first state. -/
def tides : Loop V := ⟨[], closed, [opened]⟩

def missed : BehaviorContext := behavior% "tide_ferry.json" "windows_missed"
def recurring : BehaviorContext := behavior% "tide_ferry.json" "recurring_windows"
def live : BehaviorContext := behavior% "consensus.json" "live"
def liveStates : Tree := tree% "consensus_live.cert.json"

theorem missedBound : BoundB tide "windows_missed" missed.program.scope missed := ⟨kernel_rfl%, rfl⟩
theorem recurringBound : BoundB tide "recurring_windows" recurring.program.scope recurring := ⟨kernel_rfl%, rfl⟩
theorem liveBound : BoundB consensus "live" live.program.scope live := ⟨kernel_rfl%, rfl⟩

theorem missed_fails : ViolationB tide "windows_missed" missed.program.scope ⟨3, 0⟩ tides :=
  violationB missedBound (seesB_plain rfl) kernel_rfl%

theorem recurring_starts : recurring.program.starts.all ferry.has = true := kernel_rfl%
theorem recurring_body : Clean recurring.program ferry ferry :=
  (kernel_rfl% : clean recurring.program ferry ferry = true)

theorem recurring_holds : SafeB tide "recurring_windows" recurring.program.scope [⟨3, 0⟩] [] :=
  propertyB (p := proof% "tide_ferry_recurring_windows.cert.json" "3.0") recurringBound
    (closedB recurringBound ⟨rfl, rfl⟩ recurring_starts recurring_body kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%)).1 recurring_starts recurring_body kernel_rfl%

theorem live_starts : live.program.starts.all liveStates.has = true := kernel_rfl%
theorem live_body : Clean live.program liveStates liveStates :=
  (kernel_rfl% : clean live.program liveStates liveStates = true)

theorem live_holds : SafeB consensus "live" live.program.scope [⟨5, 0⟩] [] :=
  propertyB (p := proof% "consensus_live.cert.json" "5.0") liveBound
    (closedB liveBound ⟨rfl, rfl⟩ live_starts live_body kernel_rfl%
      (show Tree.every _ _ = true from kernel_rfl%)).1 live_starts live_body kernel_rfl%

/-- The same scopes as in `V11TemporalTargets`: `expect` stays with the one that fails. -/
theorem missed_claim : Claim tide "windows_missed" (.Projected ("expect", 5) []) [] none []
    { asked := [(⟨3, 0⟩, .selected [.live])], owed := [], vacant := [], views := [],
      model := [⟨⟨2, 0⟩, false, [], []⟩, ⟨⟨2, 1⟩, false, [], []⟩] } [] (.refuted ⟨3, 0⟩ tides) :=
  (kernel_rfl% : pendingOf tide "windows_missed" (.refuted ⟨3, 0⟩ tides) = []) ▸
    claim (coverage := missed.program.scope) kernel_rfl% missed_fails

theorem recurring_claim : Claim tide "recurring_windows" .Full [] none []
    { asked := [(⟨3, 0⟩, .selected [.live])], owed := [], vacant := [], views := [],
      model := [⟨⟨2, 0⟩, false, [], []⟩, ⟨⟨2, 1⟩, true, [], []⟩] } [] (.holds [⟨3, 0⟩] []) :=
  (kernel_rfl% : pendingOf tide "recurring_windows" (.holds [⟨3, 0⟩] []) = []) ▸
    claim (coverage := recurring.program.scope) kernel_rfl% recurring_holds

theorem live_claim : Claim consensus "live" .Full [] none []
    { asked := [(⟨5, 0⟩, .selected [.live])], owed := [], vacant := [], views := [],
      model := [⟨⟨6, 0⟩, false, [], []⟩] } [] (.holds [⟨5, 0⟩] []) :=
  (kernel_rfl% : pendingOf consensus "live" (.holds [⟨5, 0⟩] []) = []) ▸
    claim (coverage := live.program.scope) kernel_rfl% live_holds

/-! ### The older verdicts, from these -/

def missedT : TemporalContext := temporal% "tide_ferry.json" "windows_missed"
def recurringT : TemporalContext := temporal% "tide_ferry.json" "recurring_windows"
def liveT : TemporalContext := temporal% "consensus.json" "live"

/-- The three models read the same by both readers, wherever their states go. -/
theorem settled_all : ferry.every missedT.fairness.settled = true ∧ ferry.every recurringT.fairness.settled = true ∧
    liveStates.every liveT.fairness.settled = true := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

theorem missed_older : ViolationT tide "windows_missed" missed.program.scope ⟨3, 0⟩ tides :=
  have ⟨_, _, _, _, _, _, _, same⟩ := agreeT (c := missedT) (g := tide) (m := "windows_missed") kernel_rfl%
      nofun fun v r =>
    Fairness.settled_iff.mp (Tree.every_mem settled_all.1 (reached_mem kernel_rfl%
      (show clean _ ferry ferry = true from kernel_rfl%) v r))
  ((same _).2 ⟨3, 0⟩ _ (by decide)).mp missed_fails

theorem recurring_older : SafeT tide "recurring_windows" recurring.program.scope [⟨3, 0⟩] :=
  have ⟨_, _, _, _, _, _, _, same⟩ := agreeT (c := recurringT) (g := tide) (m := "recurring_windows") kernel_rfl% nofun
    fun v r => Fairness.settled_iff.mp (Tree.every_mem settled_all.2.1 (reached_mem kernel_rfl%
      (show clean _ ferry ferry = true from kernel_rfl%) v r))
  ((same _).1 [⟨3, 0⟩] (by intro k hk; rw [List.mem_singleton.mp hk]; decide)).mp recurring_holds

theorem live_older : SafeT consensus "live" live.program.scope [⟨5, 0⟩] :=
  have ⟨_, _, _, _, _, _, _, same⟩ := agreeT (c := liveT) (g := consensus) (m := "live") kernel_rfl% nofun fun v r =>
    Fairness.settled_iff.mp (Tree.every_mem settled_all.2.2 (reached_mem kernel_rfl%
      (show clean _ liveStates liveStates = true from kernel_rfl%) v r))
  ((same _).1 [⟨5, 0⟩] (by intro k hk; rw [List.mem_singleton.mp hk]; decide)).mp live_holds

/-! ## What the reader of the fair requests judged -/

def par : Surface.Graph := inputGraph% "par_reach.json"
def reach : BehaviorContext := behavior% "par_reach.json" "mc"
def reachStates : Tree := tree% "par_reach_mc.cert.json"
def reachProof : FairProof := fairProof% "par_reach_mc.cert.json" "11.0"

theorem reachBound : BoundB par "mc" reach.program.scope reach := ⟨kernel_rfl%, rfl⟩
theorem reach_starts : reach.program.starts.all reachStates.has = true := kernel_rfl%
theorem reach_body : Clean reach.program reachStates reachStates :=
  (kernel_rfl% : clean reach.program reachStates reachStates = true)
theorem reach_count : reachStates.count = 393 := kernel_rfl%

def request : FairRefined := match reach.fair.judged with
  | f :: _ => f
  | [] => ⟨⟨⟨0, 0⟩, reach.model.expansion.table, 0, 0, 0, 0⟩, .none⟩

theorem reach_here : reach.fair.at_ ⟨11, 0⟩ = some request := kernel_rfl%
theorem reach_closed : closes reach.fair.temporal reachStates reachProof.ways = true := kernel_rfl%
theorem reach_covers : reachProof.covers reachStates = true := kernel_rfl%
theorem reach_stations : reachProof.stations.toList.all (stationOk reach.fair request) = true := kernel_rfl%
theorem reach_images : reachProof.images.toList.all (imageOk request) = true := kernel_rfl%
theorem reach_dead : reachProof.dead reach.fair 0 request.goals.fairness.clauses reachProof.graphs = true := kernel_rfl%

theorem reach_base : SafeB par "mc" reach.program.scope [] [] ∧
    ∀ f ∈ reach.goals, f.refined.Holds reach.refined.steps :=
  closedB reachBound ⟨kernel_rfl%, kernel_rfl%⟩ reach_starts reach_body kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%)

theorem reach_holds : SafeB par "mc" reach.program.scope [] [⟨11, 0⟩] :=
  requestB reachBound reach_base.1 reach_base.2 reach_starts reach_body
    (provesF_of reach_here reach_closed reach_covers reach_stations reach_images reach_dead)

theorem reach_claim : Claim par "mc" .Full [] none [(⟨11, 0⟩, .fair)]
    { asked := [], owed := [(⟨11, 0⟩, .selected [⟨⟨2, 0⟩, false, [], []⟩])], vacant := [], views := [],
      model := [alice, bob].map fun p => ⟨⟨10, 0⟩, false, ["p"], [p]⟩ } [] (.holds [] [⟨11, 0⟩]) :=
  (kernel_rfl% : pendingOf par "mc" (.holds [] [⟨11, 0⟩]) = []) ▸
    claim (coverage := reach.program.scope) kernel_rfl% reach_holds

def reachF : FairContext := fair% "par_reach.json" "mc"

/-- The older verdict, from this one. -/
theorem reach_older : SafeF par "mc" reach.program.scope [⟨11, 0⟩] := by
  obtain ⟨⟨plan, fs⟩, p⟩ := readB_prepared reachBound.1
  obtain ⟨qs, _, asks, _⟩ := attachedB p reachBound.1
  obtain ⟨_, _, _, _, _, same⟩ := agreeF (c := reachF) p asks kernel_rfl% nofun
  exact (same _ _ (by decide +kernel)).mp reach_holds

end F0.V11.BehaviorTargets
