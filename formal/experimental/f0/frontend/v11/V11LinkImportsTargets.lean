import V11LinkImportsQuote
import V11LinkImportsCert
import V11Refuse
import CanonicalQuote
import ComposeStatementV11

/-!
# The token ring over its three networks

`examples/effects/token_ring.spock` imports `ring_spec` with `const N = N`, and three of its four models inherit. Each
one is safe, and `live` leaves one request open: that of the spec with `weakly_fair(State::arrive)`. Everything that
the proof of this request starts from is here. `controls/imports/run.py` compiles this beside freshly exported graphs.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.ImportTargets
open Surface (Graph)
open F0.Canonical (Coverage)
open F0.V11.Compose
open F0.V11.Import
open ComposeStatementV11
open RefineStatementV11 (Outcome)

def ring : Graph := inputGraph% "token_ring.json"

/-- The two files, as the places in the results have them. -/
def here : String := "spock/examples/effects/token_ring.spock"
def there : String := "spock/examples/effects/ring_spec.spock"

/-! ## Three networks -/

def bag.flat : Flat := flat% "token_ring.json" "bag"
def bag.normal : Normal := flatComposed% "token_ring.json" "bag"
def bag.context : RefineContext := flatContext% "token_ring.json" "bag"

theorem bagFlat : flatten ring "bag" = .ok bag.flat := kernel_rfl%
theorem bagBound : BoundQ bag.flat.graph "bag" .finite .full bag.normal bag.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem bagCloses : bag.context.Safe :=
  closes_sound (all := tree% "token_ring_bag.cert.json") kernel_rfl%
theorem bagSafe : SafeI ring "bag" .finite .full := ⟨_, bagFlat, _, _, bagBound, bagCloses⟩

theorem bagClaim : ImportClaim ring "bag" .finite bag.flat.items bag.flat.origins bag.flat.copies []
    [⟨"Net", "Bag", 0⟩] .Full [] none [] (pendingOf bag.normal "bag" .finite .safe) .safe :=
  import_flat bagFlat (claim (ks := []) (ps := none) (rs := []) (scope := .Full) bagBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe bagBound bagCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

def fifo.flat : Flat := flat% "token_ring.json" "fifo"
def fifo.normal : Normal := flatComposed% "token_ring.json" "fifo"
def fifo.context : RefineContext := flatContext% "token_ring.json" "fifo"

theorem fifoFlat : flatten ring "fifo" = .ok fifo.flat := kernel_rfl%
theorem fifoBound : BoundQ fifo.flat.graph "fifo" .finite .full fifo.normal fifo.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem fifoCloses : fifo.context.Safe :=
  closes_sound (all := tree% "token_ring_fifo.cert.json") kernel_rfl%
theorem fifoSafe : SafeI ring "fifo" .finite .full := ⟨_, fifoFlat, _, _, fifoBound, fifoCloses⟩

theorem fifoClaim : ImportClaim ring "fifo" .finite fifo.flat.items fifo.flat.origins fifo.flat.copies []
    [⟨"Net", "Fifo", 0⟩] .Full [] none [] (pendingOf fifo.normal "fifo" .finite .safe) .safe :=
  import_flat fifoFlat (claim (ks := []) (ps := none) (rs := []) (scope := .Full) fifoBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe fifoBound fifoCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

def lossy.flat : Flat := flat% "token_ring.json" "lossy"
def lossy.normal : Normal := flatComposed% "token_ring.json" "lossy"
def lossy.context : RefineContext := flatContext% "token_ring.json" "lossy"

theorem lossyFlat : flatten ring "lossy" = .ok lossy.flat := kernel_rfl%
theorem lossyBound : BoundQ lossy.flat.graph "lossy" .finite .full lossy.normal lossy.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem lossyCloses : lossy.context.Safe :=
  closes_sound (all := tree% "token_ring_lossy.cert.json") kernel_rfl%
theorem lossySafe : SafeI ring "lossy" .finite .full := ⟨_, lossyFlat, _, _, lossyBound, lossyCloses⟩

theorem lossyClaim : ImportClaim ring "lossy" .finite lossy.flat.items lossy.flat.origins lossy.flat.copies []
    [⟨"Net", "Lossy", 0⟩] .Full [] none [] (pendingOf lossy.normal "lossy" .finite .safe) .safe :=
  import_flat lossyFlat (claim (ks := []) (ps := none) (rs := []) (scope := .Full) lossyBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe lossyBound lossyCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

/-- Where the entries of `bag` come from. The value of `ring_spec::N` is the first argument of the first `use`. -/
theorem bagOrigins : bag.flat.origins = [.entry here "bag" 0, .entry here "bag" 1, .entry here "bag" 2,
    .entry here "bag" 3, .entry here "bag" 4, .given ⟨here, 0⟩ 0] := kernel_rfl%

/-- `type Net = Fifo;` stands in the place of the inherited binding, and nothing else is replaced. -/
theorem fifoOrigins : fifo.flat.origins = .entry here "fifo" 0 :: bag.flat.origins.drop 1 := kernel_rfl%
theorem lossyOrigins : lossy.flat.origins = .entry here "lossy" 0 :: bag.flat.origins.drop 1 := kernel_rfl%

/-- **A lost send keeps the holder.** From the start the token may stay where it is, over the lossy network alone. -/
theorem lossyKeeps : ∀ v ∈ lossy.context.steps.context.base.starts, v ∈ lossy.context.steps.context.base.edges v := by
  have h : (lossy.context.steps.context.base.starts.all fun v => mem v (lossy.context.steps.context.base.edges v)) =
    true := kernel_rfl%
  exact fun v mv => mem_iff.mp (List.all_eq_true.mp h v mv)
theorem bagMoves : (bag.context.steps.context.base.starts.all fun v =>
    !mem v (bag.context.steps.context.base.edges v)) = true := kernel_rfl%
theorem fifoMoves : (fifo.context.steps.context.base.starts.all fun v =>
    !mem v (fifo.context.steps.context.base.edges v)) = true := kernel_rfl%

/-- Without the pass there is no verdict. -/
theorem lossyAlone : SilentQ ring "lossy" :=
  silentQ_of_refused (why := "handlers: effects in several files") kernel_rfl%

/-! ## The fair ring -/

def live.scope : Coverage :=
  .projected [("fairness", 5)] [(6, ["ring_spec::main"], ["State", "as_spec"])]

def live.flat : Flat := flat% "token_ring.json" "live"
def live.normal : Normal := flatComposed% "token_ring.json" "live"
def live.context : RefineContext := flatContext% "token_ring.json" "live"

def live.states : Tree := tree% "token_ring_live.cert.json"

theorem liveFlat : flatten ring "live" = .ok live.flat := kernel_rfl%
theorem liveBound : BoundQ live.flat.graph "live" .finite live.scope live.normal live.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem liveCloses : live.context.Safe :=
  closes_sound (all := live.states) kernel_rfl%
theorem liveSafe : SafeI ring "live" .finite live.scope := ⟨_, liveFlat, _, _, liveBound, liveCloses⟩

/-- **The claim about `live`.** Its states are safe. The fairness of the deliveries and the one request stay open. -/
theorem liveClaim : ImportClaim ring "live" .finite live.flat.items live.flat.origins live.flat.copies []
    [⟨"Net", "Lossy", 0⟩] (.Projected ("fairness", 5) [("refines", 6)]) [] none [(⟨6, 0⟩, .fair)]
    (pendingOf live.normal "live" .finite .safe) .safe :=
  import_flat liveFlat (claim (ks := []) (ps := none) (rs := [(⟨5, 0⟩, .fair)])
    (scope := .Projected ("fairness", 4) [("refines", 5)]) liveBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe liveBound liveCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

/-- No claim says that nothing is left open. -/
theorem liveNotFull {items origins copies idle bindings ks ps rs pending} :
    ¬ ImportClaim ring "live" .finite items origins copies idle bindings .Full ks ps rs pending .safe := by
  intro h
  cases (import_fixed h liveClaim).2.2.2.1

/-- The entries of `live` are those of `lossy`, then its own two, then the constant. -/
theorem liveOrigins : live.flat.origins = [.entry here "lossy" 0, .entry here "bag" 1, .entry here "bag" 2,
    .entry here "bag" 3, .entry here "bag" 4, .entry here "live" 0, .entry here "live" 1, .given ⟨here, 0⟩ 0] :=
  kernel_rfl%

/-- The request of the source, with its names resolved. -/
theorem liveOpen : (pendingOf live.normal "live" .finite .safe).map
    (fun q => (q.at_, Handle.texts q.written.spec, Handle.texts q.written.map, q.target, q.init.name.text,
      q.next.name.text)) =
    [(⟨6, 0⟩, ["ring_spec::main"], ["State", "as_spec"], "ring_spec::State", "init", "next")] := kernel_rfl%

/-- The request, its map and its actions as they run. In what is read it is at entry 5. -/
def live.asks : Duty := (duty live.normal.graph "live" ⟨5, 0⟩).get kernel_rfl%

theorem liveDuty : duty live.normal.graph "live" ⟨5, 0⟩ = some live.asks := (Option.some_get _).symm

theorem liveOwed : owed live.context live.asks.refined live.states = true := kernel_rfl%

/-- **What 12R asks holds, but for the fairness**: every start of `live` maps to a start of `ring_spec::main`, and
every step to a step of it or to none. The request is entry 1 of `live` in the source. -/
theorem liveOwes : Owes ring "live" ⟨6, 0⟩ :=
  owes liveFlat liveBound (j := ⟨5, 0⟩) kernel_rfl% (List.mem_singleton.mpr kernel_rfl%) liveDuty liveOwed

/-- **At every state, `deliver` can run if `arrive` can, and every `deliver` maps to an `arrive`.** With this, weak
fairness of the one gives weak fairness of the other. -/
theorem liveFollows : ∀ v, live.context.steps.context.Within v → live.asks.Follows "deliver" "arrive" v :=
  follows_within liveOwed kernel_rfl%

/-- The token is sent and not lost. Last state first. -/
def live.flight : List V := match live.context.steps.context.base.starts with
  | v :: _ => match (live.context.steps.context.base.edges v).find? fun w => !w.same v with
    | some w => [w, v]
    | none => []
  | [] => []

/-- **Without fairness the request is false.** Here the token is in flight. The model may stay here for good if
nothing asks for a delivery, and then the spec waits for `arrive` for good. -/
theorem liveWaits : ∃ v, live.context.steps.context.Within v ∧ live.asks.Waits "deliver" "arrive" v := by
  have h : (match live.flight with
    | v :: rest => legal live.context.steps.context.base (v :: rest) && live.context.steps.context.passes (v :: rest) &&
        live.asks.waits "deliver" "arrive" v
    | [] => false) = true := kernel_rfl%
  split at h
  · rename_i v rest _
    simp only [Bool.and_eq_true] at h
    exact ⟨v, path_within (legal_sound h.1.1).1 h.1.2, Duty.waits_sound h.2⟩
  · cases h

end F0.V11.ImportTargets
