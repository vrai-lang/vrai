import ComposeCheck
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.ComposeMap.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``ProofData, ``Locations, ``Evidence, ``Reason,
      ``Report, ``Decision, ``failureReason, ``replay,
      ``innerScope, ``locate, ``describe, ``checkNormal,
      ``size, ``checkCompose, ``replay_sound, ``locate_sound,
      ``checkNormal_sound, ``checkCompose_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def plain (n : Int) : V := .con 0 [.int n]
def cell (n : Int) : V := .con 0 [plain n, .int n]
def pair (v : Int → V) : ProofData := .tree (.node (.node .leaf (v 0) .leaf) (v 1) .leaf)
def jump (v : Int → V) : ProofData := .state [v 2, v 0] 0

/-- The model replaces its parent's first entry. All three other
entries keep the parent's position. No linker is run to make evidence. -/
def inherited : Locations :=
  let f := "handler.spock"
  ⟨(List.range 11).map (fun i => ⟨f, i⟩),
    .entry f "binding_bad" 0 :: [1, 2, 3].map (fun i => .entry f "binding_ok" i), []⟩

def bound (handler : String) : List Handle.Binding := [⟨"Counter", handler, 0⟩]

def summary (r : Report) : String :=
  match r.out with
  | .safe => "safe"
  | .violation tr (.predicateFalse i) => s!"predicateFalse {i} length {tr.length}"
  | _ => "unexpected failure"

def check (g : Surface.Graph) (m label : String) (e : Evidence)
    (want : Except Reason (Option Locations × ProofData)) (mapped := false) (limit := 3) : IO Unit := do
  unless g.lowered.lookup m == some none do
    throw (IO.userError s!"lowering failed for {m} {repr (g.lowered.lookup m)}")
  let got := checkCompose g m limit e
  let actual := match got with
    | .error why => s!"refused {repr why}"
    | .ok (.direct r) => s!"Claim {summary r}"
    | .ok (.imported loc r) => s!"ImportClaim {summary r} origins {repr loc.origins}"
  let expected := match want with
    | .error why => s!"refused {repr why}"
    | .ok (loc, data) =>
      let tag := if loc.isSome then "ImportClaim" else "Claim"
      match data with
      | .tree _ => tag ++ " safe"
      | .state tr i => s!"{tag} predicateFalse {i} length {tr.length}"
  let matchesReport := fun (r : Report) (data : ProofData) =>
    let verdict := match data, r.out with
      | .tree _, .safe => true
      | .state tr i, .violation tr' (.predicateFalse j) => decide (i = j ∧ tr = tr')
      | _, _ => false
    let openRequest : Bool := match data with | .tree _ => false | .state .. => mapped
    let omitted : List (String × Nat) := if openRequest then [("refines", 6)] else []
    let pending : List (Nat × Nat × Nat) := r.pending.map fun (q : Request) => (q.at_.position, q.at_.index, q.pending.position)
    let settings : List (String × Nat) := if mapped then [("constraints", 4)] else []
    let listing : Option Listing := if mapped then some ⟨5, ["different"]⟩ else none
    let standings : List (Occurrence × Standing) := if mapped then [(⟨6, 0⟩, .selected)] else []
    let positions : List (Nat × Nat × Nat) := if openRequest then [(6, 0, 6)] else []
    verdict && decide (r.bindings = e.bindings) && decide (r.scope.omitted = omitted) &&
      decide (r.settings = settings) && decide (r.listing = listing) &&
      decide (r.standings = standings) && (pending == positions)
  let pass := match want, got with
    | .error a, .error b => decide (a = b)
    | .ok (none, data), .ok (.direct r) => matchesReport r data
    | .ok (some a, data), .ok (.imported b r) => decide (a = b) && matchesReport r data
    | _, _ => false
  let detail := s!"{g.entry}::{m} {label} limit={limit} expected {expected}, actual {actual}"
  unless pass do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def callbacks : IO Unit := do
  let g ← fixture "callback.spock"
  let good : Evidence := ⟨pair plain, [], none⟩
  let bad : Evidence := ⟨jump plain, [], none⟩
  check g "callback_ok" "toggle" good (.ok (none, pair plain))
  check g "callback_bad" "jump" bad (.ok (none, jump plain))
  check g "callback_bad" "stale toggle tree" good (.error .closure)
  check g "callback_ok" "missing continuation"
    { good with proof := .tree (.node .leaf (plain 0) .leaf) } (.error .closure)
  check g "callback_bad" "wrong slot" { bad with proof := .state [plain 2, plain 0] 1 } (.error .predicate)
  check g "callback_bad" "missing start" { bad with proof := .state [plain 2] 0 } (.error .predicate)
  check g "callback_ok" "limit reached" good (.error .limit) false 2
  check g "callback_bad" "trace limit" bad (.error .limit) false 2
  check g "callback_bad" "wrong statement" { bad with locations := some inherited } (.error .locations)

def handlers : IO Unit := do
  let g ← fixture "handler.spock"
  let good : Evidence := ⟨pair cell, bound "Cell", none⟩
  let bad : Evidence := ⟨jump cell, bound "Double", some inherited⟩
  check g "binding_ok" "Cell" good (.ok (none, pair cell))
  check g "binding_bad" "Double" bad (.ok (some inherited, jump cell))
  check g "binding_ok" "handler swap" { good with bindings := bad.bindings } (.error .bindings)
  check g "binding_bad" "handler swap" { bad with bindings := good.bindings } (.error .bindings)
  check g "binding_bad" "reordered origins"
    { bad with locations := some { inherited with origins := inherited.origins.reverse } } (.error .locations)
  check g "binding_bad" "missing declaration"
    { bad with locations := some { inherited with items := inherited.items.tail } } (.error .locations)
  check g "binding_bad" "bogus copy"
    { bad with locations := some { inherited with copies := [⟨"Counter", "Double", "extra"⟩] } } (.error .locations)
  check g "binding_bad" "missing import receipt" { bad with locations := none } (.error .locations)
  check g "binding_bad" "wrong closure" { bad with proof := pair cell } (.error .closure)

def positions : IO Unit := do
  let g ← fixture "mapped.spock"
  check g "cycle" "moved constraints, listing and request"
    ⟨pair cell, bound "Cell", none⟩ (.ok (none, pair cell)) true
  check g "skip" "moved omission and pending request"
    ⟨jump cell, bound "Double", none⟩ (.ok (none, jump cell)) true
  -- A finite request beside a fair one must stop before replay, even on an empty tree.
  check g "mixed" "unsupported mixed requests"
    ⟨.tree .leaf, bound "Cell", none⟩ (.error .unsupported)
  let h ← fixture "exceptions.spock"
  let e : Evidence := ⟨.state [plain 1, plain 0] 0, [], none⟩
  check h "faults" "division by zero" e (.error .fault)
  check h "gaps" "subset limit" e (.error .gap)
  check h "projected" "unjudged expectation" { e with proof := pair plain } (.error .description)

end F0.V11.Compiled.ComposeMap.Controls

open F0.V11.Compiled.ComposeMap.Controls in
def main : IO Unit := do
  callbacks
  handlers
  positions
