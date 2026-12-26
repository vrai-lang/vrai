import V11LinkImportsQuote
import V11LinkImportsCert
import V11ElabPredicate
import V11Refuse
import CanonicalQuote
import ComposeStatementV11

/-!
# Imports, shared handlers and split files

The models of `controls/imports`: an effect of another file beside one of the same name, one struct for two effects, and
generic functions of another file. Then claims that must not hold, and the function of `V11ElabPredicate` beside the
same one written by hand. `controls/imports/run.py` compiles this beside the exported graphs, and compares each
model with the Rust engine.
-/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace F0.V11.ImportControls
open Surface (Graph)
open F0.Canonical (Coverage)
open F0.V11.Compose
open F0.V11.Import
open ComposeStatementV11

/-! ## An effect of another file -/

def mailbox : Graph := inputGraph% "mailbox.json"
def box : String := "controls/imports/mailbox.spock"

def slot.flat : Flat := flat% "mailbox.json" "slot"
def slot.normal : Normal := flatComposed% "mailbox.json" "slot"
def slot.context : RefineContext := flatContext% "mailbox.json" "slot"

theorem slotFlat : flatten mailbox "slot" = .ok slot.flat := kernel_rfl%
theorem slotBound : BoundQ slot.flat.graph "slot" .finite .full slot.normal slot.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem slotCloses : slot.context.Safe :=
  closes_sound (all := tree% "mailbox_slot.cert.json") kernel_rfl%
theorem slotSafe : SafeI mailbox "slot" .finite .full := ⟨_, slotFlat, _, _, slotBound, slotCloses⟩

def bag.flat : Flat := flat% "mailbox.json" "bag"
def bag.normal : Normal := flatComposed% "mailbox.json" "bag"
def bag.context : RefineContext := flatContext% "mailbox.json" "bag"

theorem bagFlat : flatten mailbox "bag" = .ok bag.flat := kernel_rfl%
theorem bagBound : BoundQ bag.flat.graph "bag" .finite .full bag.normal bag.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem bagCloses : bag.context.Safe :=
  closes_sound (all := tree% "mailbox_bag.cert.json") kernel_rfl%
theorem bagSafe : SafeI mailbox "bag" .finite .full := ⟨_, bagFlat, _, _, bagBound, bagCloses⟩

def loses.flat : Flat := flat% "mailbox.json" "slot_loses"
def loses.normal : Normal := flatComposed% "mailbox.json" "slot_loses"
def loses.context : RefineContext := flatContext% "mailbox.json" "slot_loses"

theorem losesFlat : flatten mailbox "slot_loses" = .ok loses.flat := kernel_rfl%
theorem losesBound : BoundQ loses.flat.graph "slot_loses" .finite .full loses.normal loses.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem losesFails : ViolationI mailbox "slot_loses" .finite .full (trace% "mailbox_slot_loses.cert.json")
    (.state (.predicateFalse 2)) := ⟨_, losesFlat, stateQ losesBound kernel_rfl%⟩

def lost.flat : Flat := flat% "mailbox.json" "lost"
def lost.normal : Normal := flatComposed% "mailbox.json" "lost"
def lost.context : RefineContext := flatContext% "mailbox.json" "lost"

theorem lostFlat : flatten mailbox "lost" = .ok lost.flat := kernel_rfl%
theorem lostBound : BoundQ lost.flat.graph "lost" .finite .full lost.normal lost.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem lostCloses : lost.context.Safe :=
  closes_sound (all := tree% "mailbox_lost.cert.json") kernel_rfl%
theorem lostSafe : SafeI mailbox "lost" .finite .full := ⟨_, lostFlat, _, _, lostBound, lostCloses⟩

/-- **The two effects named `Net` stay two**, each with its own handler. Entry 1 is inherited. -/
theorem bagClaim : ImportClaim mailbox "bag" .finite bag.flat.items bag.flat.origins bag.flat.copies []
    [⟨"wire::Net", "wire::Bag", 0⟩, ⟨"Net", "Slot", 1⟩] .Full [] none []
    (pendingOf bag.normal "bag" .finite .safe) .safe :=
  import_flat bagFlat (claim (ks := []) (ps := none) (rs := []) (scope := .Full) bagBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe bagBound bagCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

/-- Each binding is where it is written: the first in `bag`, the second in `slot`. The last entry is the argument
of the `use`. -/
theorem bagOrigins : bag.flat.origins = [.entry box "bag" 0, .entry box "slot" 1, .entry box "slot" 2,
    .entry box "slot" 3, .entry box "slot" 4, .entry box "bag" 1, .entry box "slot" 6, .given ⟨box, 0⟩ 0] :=
  kernel_rfl%

/-- Both handlers named `Slot` and both effects named `Net` are there. -/
theorem slotNames : (slot.flat.graph.files.flatMap (·.ast.items.filterMap nameAt)) =
    ["wire::CAP", "wire::Id", "wire::Sent", "wire::Net", "wire::Slot", "wire::Bag", "SIZE", "Net", "Slot", "Lost",
      "State"] := kernel_rfl%

/-- Every declaration of both files is in the flat file. -/
theorem bagWhole : ∃ n f x, flatten mailbox "bag" = .ok n ∧ bag.flat.items = n.items ∧
    bag.flat.origins = n.origins ∧ Placed mailbox "bag" n f x := (import_items bagClaim kernel_rfl%).2

/-- Without the pass there is no verdict. -/
theorem slotAlone : SilentQ mailbox "slot" := silentQ_of_refused 
  (why := "generics: generic functions or callbacks in several files") kernel_rfl%

theorem losesNeverSafe {scope} : ¬ SafeI mailbox "slot_loses" .finite scope := fun h => exclusiveI h losesFails

/-! ## One struct for two effects -/

def shared : Graph := inputGraph% "shared.json"

def both.flat : Flat := flat% "shared.json" "both"
def both.normal : Normal := flatComposed% "shared.json" "both"
def both.context : RefineContext := flatContext% "shared.json" "both"

theorem bothFlat : flatten shared "both" = .ok both.flat := kernel_rfl%
theorem bothBound : BoundQ both.flat.graph "both" .finite .full both.normal both.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem bothCloses : both.context.Safe :=
  closes_sound (all := tree% "shared_both.cert.json") kernel_rfl%
theorem bothSafe : SafeI shared "both" .finite .full := ⟨_, bothFlat, _, _, bothBound, bothCloses⟩

def skewed.flat : Flat := flat% "shared.json" "skewed"
def skewed.normal : Normal := flatComposed% "shared.json" "skewed"
def skewed.context : RefineContext := flatContext% "shared.json" "skewed"

theorem skewedFlat : flatten shared "skewed" = .ok skewed.flat := kernel_rfl%
theorem skewedBound : BoundQ skewed.flat.graph "skewed" .finite .full skewed.normal skewed.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem skewedCloses : skewed.context.Safe :=
  closes_sound (all := tree% "shared_skewed.cert.json") kernel_rfl%
theorem skewedSafe : SafeI shared "skewed" .finite .full := ⟨_, skewedFlat, _, _, skewedBound, skewedCloses⟩

def fails.flat : Flat := flat% "shared.json" "fails"
def fails.normal : Normal := flatComposed% "shared.json" "fails"
def fails.context : RefineContext := flatContext% "shared.json" "fails"

theorem failsFlat : flatten shared "fails" = .ok fails.flat := kernel_rfl%
theorem failsBound : BoundQ fails.flat.graph "fails" .finite .full fails.normal fails.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem failsFails : ViolationI shared "fails" .finite .full (trace% "shared_fails.cert.json")
    (.state (.predicateFalse 1)) := ⟨_, failsFlat, stateQ failsBound kernel_rfl%⟩

/-- **Each effect has its own copy**, so an instance of the one is no instance of the other. -/
theorem skewedCopies : skewed.flat.copies = [⟨"Up", "Cell", "Cell as Up"⟩, ⟨"Down", "Cell", "Cell as Down"⟩] :=
  kernel_rfl%

theorem skewedClaim : ImportClaim shared "skewed" .finite skewed.flat.items skewed.flat.origins skewed.flat.copies []
    [⟨"Up", "Cell as Up", 0⟩, ⟨"Down", "Cell as Down", 1⟩] .Full [] none []
    (pendingOf skewed.normal "skewed" .finite .safe) .safe :=
  import_flat skewedFlat (claim (ks := []) (ps := none) (rs := []) (scope := .Full) skewedBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe skewedBound skewedCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

/-- The effect, the owner and the operations of each implementation in the flat file. -/
def implsOf (g : Graph) : List (List String × String × List String) :=
  g.files.flatMap fun f => f.ast.items.filterMap fun
    | .impl i => i.traitPath.map fun p => (Handle.texts p, i.ty.text, i.items.map (·.name.text))
    | _ => none

/-- An operation is found by its effect, its handler and its name. No copy has one of the other effect. -/
theorem skewedImpls : implsOf skewed.flat.graph =
    [(["Up"], "Cell as Up", ["low", "rise", "stay"]), (["Down"], "Cell as Down", ["high", "fall"])] := kernel_rfl%

/-- Without the pass there is no verdict. -/
theorem sharedAlone : SilentQ shared "both" := silentQ_of_refused (why := "handlers: a handler bound twice") kernel_rfl%

/-! ## Generic functions of another file -/

def pipeline : Graph := inputGraph% "pipeline.json"

def calibrated.flat : Flat := flat% "pipeline.json" "calibrated_batch"
def calibrated.normal : Normal := flatComposed% "pipeline.json" "calibrated_batch"
def calibrated.context : RefineContext := flatContext% "pipeline.json" "calibrated_batch"

theorem calibratedFlat : flatten pipeline "calibrated_batch" = .ok calibrated.flat := kernel_rfl%
theorem calibratedBound : BoundQ calibrated.flat.graph "calibrated_batch" .finite .full
    calibrated.normal calibrated.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem calibratedCloses : calibrated.context.Safe :=
  closes_sound (all := tree% "pipeline_calibrated_batch.cert.json") kernel_rfl%
theorem calibratedSafe : SafeI pipeline "calibrated_batch" .finite .full :=
  ⟨_, calibratedFlat, _, _, calibratedBound, calibratedCloses⟩

def unclipped.flat : Flat := flat% "pipeline.json" "unclipped_gain"
def unclipped.normal : Normal := flatComposed% "pipeline.json" "unclipped_gain"
def unclipped.context : RefineContext := flatContext% "pipeline.json" "unclipped_gain"

theorem unclippedFlat : flatten pipeline "unclipped_gain" = .ok unclipped.flat := kernel_rfl%
theorem unclippedBound : BoundQ unclipped.flat.graph "unclipped_gain" .finite (.projected [("expect", 4)] [])
    unclipped.normal unclipped.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem unclippedFails : ViolationI pipeline "unclipped_gain" .finite (.projected [("expect", 4)] [])
    (trace% "pipeline_unclipped_gain.cert.json")
    (.state (.predicateFalse 0)) := ⟨_, unclippedFlat, stateQ unclippedBound kernel_rfl%⟩

def units.flat : Flat := flat% "pipeline.json" "units"
def units.normal : Normal := flatComposed% "pipeline.json" "units"
def units.context : RefineContext := flatContext% "pipeline.json" "units"

theorem unitsFlat : flatten pipeline "units" = .ok units.flat := kernel_rfl%
theorem unitsBound : BoundQ units.flat.graph "units" .finite .full units.normal units.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem unitsCloses : units.context.Safe :=
  closes_sound (all := tree% "pipeline_units.cert.json") kernel_rfl%
theorem unitsSafe : SafeI pipeline "units" .finite .full := ⟨_, unitsFlat, _, _, unitsBound, unitsCloses⟩

def captures.flat : Flat := flat% "pipeline.json" "captures"
def captures.normal : Normal := flatComposed% "pipeline.json" "captures"
def captures.context : RefineContext := flatContext% "pipeline.json" "captures"

theorem capturesFlat : flatten pipeline "captures" = .ok captures.flat := kernel_rfl%
theorem capturesBound : BoundQ captures.flat.graph "captures" .finite .full captures.normal captures.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem capturesCloses : captures.context.Safe :=
  closes_sound (all := tree% "pipeline_captures.cert.json") kernel_rfl%
theorem capturesSafe : SafeI pipeline "captures" .finite .full := ⟨_, capturesFlat, _, _, capturesBound, capturesCloses⟩

theorem calibratedClaim : ImportClaim pipeline "calibrated_batch" .finite calibrated.flat.items
    calibrated.flat.origins calibrated.flat.copies []
    [] .Full [] none [] (pendingOf calibrated.normal "calibrated_batch" .finite .safe) .safe :=
  import_flat calibratedFlat (claim (ks := []) (ps := none) (rs := []) (scope := .Full) calibratedBound
    (RefineStatementV11.claim kernel_rfl% (verdict_safe calibratedBound calibratedCloses))
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%)

/-- Two functions named `count` have instances, each by its unit, and no function is left over. -/
theorem calibratedCopies : calibrated.normal.generic.instances.map (·.function) =
    ["stages::map_seq", "stages::count", "count"] := kernel_rfl%

/-- Without the pass there is no verdict. -/
theorem calibratedAlone : SilentQ pipeline "calibrated_batch" := silentQ_of_refused
  (why := "generics: generic functions or callbacks in several files") kernel_rfl%

/-! ## The original in one file

The pass leaves it as it is, and the claims about it are those of `Claim`, word for word. -/

def original : Graph := inputGraph% "generic_pipeline.json"
def orders : Graph := inputGraph% "order_pipeline.json"

theorem originalPlain {m route items origins copies idle bindings scope ks ps rs pending out} :
    ImportClaim original m route items origins copies idle bindings scope ks ps rs pending out ↔
      items = [] ∧ origins = [] ∧ copies = [] ∧ Claim original m route idle bindings scope ks ps rs pending out :=
  import_plain kernel_rfl%

/-! ### The orders, whose actions take a struct apart with `let` -/

def validated.flat : Flat := flat% "order_pipeline.json" "validated_orders"
def validated.normal : Normal := flatComposed% "order_pipeline.json" "validated_orders"
def validated.context : RefineContext := flatContext% "order_pipeline.json" "validated_orders"

theorem validatedFlat : flatten orders "validated_orders" = .ok validated.flat := kernel_rfl%
theorem validatedBound : BoundQ validated.flat.graph "validated_orders" .finite .full
    validated.normal validated.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem validatedCloses : validated.context.Safe :=
  closes_sound (all := tree% "order_pipeline_validated_orders.cert.json") kernel_rfl%
theorem validatedSafe : SafeI orders "validated_orders" .finite .full :=
  ⟨_, validatedFlat, _, _, validatedBound, validatedCloses⟩

def unchecked.flat : Flat := flat% "order_pipeline.json" "unchecked_discount"
def unchecked.normal : Normal := flatComposed% "order_pipeline.json" "unchecked_discount"
def unchecked.context : RefineContext := flatContext% "order_pipeline.json" "unchecked_discount"

theorem uncheckedFlat : flatten orders "unchecked_discount" = .ok unchecked.flat := kernel_rfl%
theorem uncheckedBound : BoundQ unchecked.flat.graph "unchecked_discount" .finite (.projected [("expect", 4)] [])
    unchecked.normal unchecked.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem uncheckedFails : ViolationI orders "unchecked_discount" .finite (.projected [("expect", 4)] [])
    (trace% "order_pipeline_unchecked_discount.cert.json")
    (.state (.predicateFalse 0)) := ⟨_, uncheckedFlat, stateQ uncheckedBound kernel_rfl%⟩

/-! ## Guards of an action, and predicates that are patterns -/

def patterns : Graph := inputGraph% "patterns.json"

def guarded.flat : Flat := flat% "patterns.json" "guarded"
def guarded.normal : Normal := flatComposed% "patterns.json" "guarded"
def guarded.context : RefineContext := flatContext% "patterns.json" "guarded"

def guarded.states : Tree := tree% "patterns_guarded.cert.json"

theorem guardedFlat : flatten patterns "guarded" = .ok guarded.flat := kernel_rfl%
theorem guardedBound : BoundQ guarded.flat.graph "guarded" .finite (.projected [("properties", 3)] [])
    guarded.normal guarded.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem guardedCloses : guarded.context.Safe :=
  closes_sound (all := guarded.states) kernel_rfl%
theorem guardedSafe : SafeI patterns "guarded" .finite (.projected [("properties", 3)] []) :=
  ⟨_, guardedFlat, _, _, guardedBound, guardedCloses⟩

def falls.flat : Flat := flat% "patterns.json" "falls"
def falls.normal : Normal := flatComposed% "patterns.json" "falls"
def falls.context : RefineContext := flatContext% "patterns.json" "falls"

theorem fallsFlat : flatten patterns "falls" = .ok falls.flat := kernel_rfl%
theorem fallsBound : BoundQ falls.flat.graph "falls" .finite .full falls.normal falls.context :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem fallsFails : ViolationI patterns "falls" .finite .full (trace% "patterns_falls.cert.json")
    (.state (.predicateFalse 1)) := ⟨_, fallsFlat, stateQ fallsBound kernel_rfl%⟩

def stateType : Surface.TypeExpr := .mk (.path ⟨[⟨"State", ⟨0, 0⟩⟩], ⟨0, 0⟩⟩ []) ⟨0, 0⟩
def intType : Surface.TypeExpr := .mk (.path ⟨[⟨"Int", ⟨0, 0⟩⟩], ⟨0, 0⟩⟩ []) ⟨0, 0⟩

/-- The closure in `moves`, which is `all k in 0..=5 { always(<closure>) }`. -/
def closure : Option Surface.Expr := (patterns.files.flatMap fun f => f.ast.items.flatMap fun
  | .impl i => i.items.filterMap fun f => match f.body with
    | .mk [] (.mk (.quant .all _ (.mk [] (.mk (.call _ [.mk none p]) _) _)) _) _ => some p
    | _ => none
  | _ => []).head?

/-- The function that the adapter gives for it. The order of `k` and the states is not that of the source. -/
def lifted : Except String Surface.FnItem := match closure with
  | none => .error "no closure"
  | some e => (predicate stateType e).map fun p =>
    p.fn ⟨"lifted", p.span⟩ [.mk ⟨"k", p.span⟩ intType p.span, .mk ⟨"to", p.span⟩ intType p.span]

/-- Two states, then `k`. The `to` around the formula is not taken, because the second pattern binds that name. -/
theorem liftedParams : (lifted.toOption.map fun f => (f.params.map fun | .mk x _ _ => x.text)) =
    some ["state?0", "state?1", "k"] := kernel_rfl%

/-- The names that the patterns bind are those four. The type and the fields in front of a pattern are not among them, so
a local of the formula that is called `State` or `box` is taken along if the body reads it. -/
theorem liftedBinds : (closure.bind fun e => (predicate stateType e).toOption).map (·.bound) =
    some ["at_", "n", "to", "m"] := kernel_rfl%

def listed : Tree → List V
  | .leaf => []
  | .node l v r => listed l ++ v :: listed r

/-- The answers of a function of three arguments on all pairs of states and all `k` up to 5. -/
def answers (name : String) (swap : Bool) : Option (List Bool) := do
  let f ← lifted.toOption
  let file ← patterns.files.head?
  let g := { patterns with files := [{ file with ast := ⟨file.ast.items ++ [.fn f]⟩ }] }
  let .ok (plan, _) := prepare g "guarded" | none
  let .ok (env, defs, _) := scene plan "guarded" | none
  let (i, _) ← callable env.funcs "" name
  let .ok p := link env [(false, i)] | none
  let states := listed guarded.states
  (states.flatMap fun a => states.flatMap fun b => (List.range 6).map fun k => (a, b, k)).mapM fun (a, b, k) =>
    match eval { p with defs } budget [] (.call i [.lit (if swap then b else a), .lit (if swap then a else b),
        .lit (.int k)]) with
    | .ok (.bool x) => some x
    | _ => none

/-- Does the lifted function give what the one written by hand gives? A missing answer is a no. -/
def agrees (swap : Bool) : Bool := match answers "lifted" swap, answers "by_hand" false with
  | some xs, some ys => xs == ys
  | _, _ => false

/-- **The function is the predicate of the source**: it agrees with the one written by hand on every pair of states
and every `k`, and neither is constant. With the states in the other order it does not agree. -/
theorem liftedAgrees : agrees false = true ∧ agrees true = false ∧
    (answers "lifted" false).any (fun xs => xs.contains true && xs.contains false) = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

end F0.V11.ImportControls
