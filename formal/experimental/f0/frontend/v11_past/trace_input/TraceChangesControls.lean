import TraceChanges
import TraceInputControls

/-! The ordinary reports supply candidate paths and independent expected
results. Only the ordered parser dumps supply observations to the checker. -/
namespace F0.V11.TraceChanges.Controls
open TraceInput
open TraceInput.Controls (component forked paths)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def holeOK : Envelope := changes% "hole_ok.changes.json"
def holeBad : Envelope := changes% "hole_bad.changes.json"
def componentOK : Envelope := changes% "component_ok.changes.json"
def componentBad : Envelope := changes% "component_bad.changes.json"

def actual := paths.headD []
def fixed (e : Envelope) := check component "component_ok" e actual

-- A weaker reader only consumes the common, correct first row.
def firstOnly (e : Envelope) : Bool :=
  decide (check component "component_ok" {e with rows := e.rows.take 1} (actual.take 1) = .agrees)

def results := [holeOK, holeBad, componentOK, componentBad].map fixed

theorem swap_observations :
    paths = [actual, actual, actual, actual] ∧
    results = [.agrees, .differs ⟨2, "n", 0, 4, 3⟩, .agrees, .differs ⟨2, "n", 1, 2, 1⟩] ∧
    firstOnly holeBad = true ∧ firstOnly componentBad = true := by decide +kernel

open Lean in
elab "reports% " file:str : term => do
  let decode := Surface.list (Surface.pair Surface.str (Surface.list Surface.int))
  match Json.parse (← IO.FS.readFile file.getString) >>= decode with
  | .ok rs => return toExpr rs
  | .error why => throwError "ordinary reports: {why}"

def observation : Result → String × List Int
  | .agrees => ("matches", [])
  | .differs d => (d.field, [Int.ofNat d.line, Int.ofNat d.index, d.seen, d.actual])
  | _ => ("refused", [])

theorem ordinary_agreement :
    results.map observation = reports% "reports.json" := by decide +kernel

def multi : Envelope := changes% "multi.changes.json"
def ordered : Envelope := changes% "ordered.changes.json"
def shifted : Envelope := changes% "shifted.changes.json"

-- The earlier change wins even when its component index is greater.
-- The hole in (1, _) cannot mask the mismatch in column zero.
theorem positions :
    fixed multi = .agrees ∧ fixed ordered = .differs ⟨3, "n", 1, 2, 1⟩ ∧
    firstOnly ordered = true ∧ fixed shifted = .differs ⟨2, "n", 0, 1, 3⟩ ∧
    firstOnly shifted = true := by decide +kernel

def refusals : List (Envelope × Reason) :=
  [(changes% "unknown.changes.json", .field),
   (changes% "masked.changes.json", .bounds),
   (changes% "index.changes.json", .path),
   (changes% "projection.changes.json", .expression),
   (changes% "negative.changes.json", .negative),
   (changes% "minimum.changes.json", .negative),
   (changes% "overlap.changes.json", .overlap),
   (changes% "duplicate.changes.json", .overlap),
   (changes% "late.changes.json", .bounds)]

theorem unsupported_rows :
    refusals.all (fun (e, why) => firstOnly e && decide (fixed e = .unsupported why)) = true := by
  decide +kernel

-- An edge satisfying the changes can still enter a state with a diagnostic.
def unsafeJump : Bool :=
  match loadLayout component "component_bad" with
  | some (p, layout) =>
    match p.starts with
    | [s] =>
      (p.edges s).any fun t =>
        let run := [s, t]
        (match p.diagnostic t with | .ok (some (.predicateFalse _)) => true | _ => false) &&
        aligned (fun (row : List (V → Bool)) v => row.all (· v)) (tests layout componentBad) run &&
          decide (check component "component_bad" componentBad run = .illegal)
    | _ => false
  | _ => false

theorem invariant_matters : unsafeJump = true := by decide +kernel

def mixed : Envelope := changes% "mixed.changes.json"
def shortTuple : Envelope := changes% "short.changes.json"

def branchChecks : Bool :=
  match loadLayout forked "forked", mixed.rows, shortTuple.rows with
  | some (p, layout), [a, b], [r] =>
    match p.starts with
    | [s] =>
      let runs := (p.edges s).map fun t => [s, t]
      let single := fun c => {mixed with rows := [a, {b with changes := [c]}]}
      let splitOK := b.changes.all fun c =>
        runs.any fun run => decide (check forked "forked" (single c) run = .agrees)
      let zipOK := match r.changes, tupleAt layout "lanes" s with
        | [⟨_, .mk (.tuple es) _, _⟩], some vs =>
          (es.zip vs).all fun pair => element pair.1 pair.2
        | _, _ => false
      runs.length == 2 && b.changes.length == 2 && splitOK &&
        runs.all (fun run => match check forked "forked" mixed run with
          | .differs _ => true
          | _ => false) &&
        zipOK && decide (check forked "forked" shortTuple [s] = .unsupported .arity)
    | _ => false
  | _, _, _ => false

theorem forked_rows : branchChecks = true := by decide +kernel

-- At the capture boundary compare against the original ordered JSON.
-- Membership alone accepts both corruptions. These checks run before
-- acceptance and supply no proof terms to the kernel.
open Lean in
run_cmd do
  let .ok j := Json.parse (← IO.FS.readFile "multi.changes.json") | throwError "bad multi"
  let .ok e := Wire.decode j | throwError "multi failed to decode"
  let r :: rs := e.rows | throwError "missing multi row"
  unless r.changes.length == 2 do throwError "missing changes"
  for cs in [r.changes.take 1, r.changes.reverse] do
    let altered := {e with rows := {r with changes := cs} :: rs}
    unless cs.all (fun c => r.changes.any (fun d => Wire.encChange c == Wire.encChange d)) &&
        Wire.encode altered != j do throwError "ordered comparison"
  let .ok bad := Json.parse (← IO.FS.readFile "malformed.json") >>= Surface.arr
    | throwError "malformed controls unavailable"
  unless bad.length == 8 do throwError "missing wire controls"
  for item in bad do
    let .ok _ := item.getObjVal? "rows" | throwError "weak envelope check failed"
    if let .ok _ := Wire.decode item then throwError "accepted malformed envelope"
  logInfo "ordered comparison and malformed wire controls passed"

open Lean in
run_cmd do
  for root in [``layout_bound, ``agrees_sound, ``swap_observations, ``ordinary_agreement,
      ``positions, ``unsupported_rows, ``invariant_matters, ``forked_rows] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceChanges.Controls
