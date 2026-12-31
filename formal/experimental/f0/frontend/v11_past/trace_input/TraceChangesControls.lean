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

def overlap : Envelope := changes% "overlap.changes.json"
def duplicate : Envelope := changes% "duplicate.changes.json"

-- The base candidate ignores conflicts between changes in the same row.
def weakTests (layout : Layout) (e : Envelope) : List (List (V → Bool)) :=
  e.rows.map fun r => r.changes.map fun c => fun s =>
    match observe layout r c s with
    | .ok none => true
    | _ => false

def weakCandidate (e : Envelope) : Bool :=
  match loadLayout component "component_ok" with
  | some (p, layout) => candidate p (weakTests layout e) actual
  | none => false

theorem conflict_discriminator :
    weakCandidate overlap = true ∧ fixed overlap = .unsupported .overlap ∧
    weakCandidate duplicate = true ∧ fixed duplicate = .unsupported .overlap ∧
    weakCandidate componentBad = false ∧ fixed componentBad = .differs ⟨2, "n", 1, 2, 1⟩ := by
  decide +kernel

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

def projection : Envelope := changes% "projection.changes.json"
def late : Envelope := changes% "late.changes.json"

def refusals : List (Envelope × Reason) :=
  [(changes% "unknown.changes.json", .field),
   (changes% "masked.changes.json", .bounds),
   (changes% "index.changes.json", .path),
   (projection, .expression),
   (changes% "negative.changes.json", .negative),
   (changes% "minimum.changes.json", .negative),
   (overlap, .overlap),
   (duplicate, .overlap),
   (late, .bounds)]

theorem unsupported_rows :
    refusals.all (fun (e, why) => firstOnly e && decide (fixed e = .unsupported why)) = true := by
  decide +kernel

-- None means preparation refused. Some false is a prepared comparison
-- that fails on the supplied path. Neither rules out a different path.
def trial (e : Envelope) : Option Bool :=
  match prepare component "component_ok" e with
  | .error _ => none
  | .ok plan => some (candidate plan.program plan.tests actual)

def refused (e : Envelope) (why : Reason) : Bool :=
  match prepare component "component_ok" e with
  | .error reason => decide (reason = why)
  | .ok _ => false

theorem prepared_reports :
    [holeOK, holeBad, componentOK, componentBad, multi, ordered, shifted].map trial =
      [some true, some false, some true, some false, some true, some false, some false] := by
  decide +kernel

theorem invalid_before_comparison :
    refusals.all (fun (e, why) => refused e why) = true ∧
    refused {multi with rows := []} .row = true ∧
    refused {multi with rows := multi.rows.map fun r => {r with changes := []}} .row = true := by
  decide +kernel

-- A reader dropping the second write misses both the duplicate and a
-- bounds error after the first differing literal.
def truncateWrites (e : Envelope) : Envelope :=
  {e with rows := e.rows.map fun r => {r with changes := r.changes.take 1}}

theorem discarded_writes :
    trial (truncateWrites duplicate) = some true ∧ refused duplicate .overlap = true ∧
    trial (truncateWrites late) = some false ∧
    fixed (truncateWrites late) = .differs ⟨2, "n", 0, 4, 3⟩ ∧ refused late .bounds = true ∧
    weakCandidate projection = false ∧ refused projection .expression = true ∧
    trial componentBad = some false := by decide +kernel

-- Change the first literal in the late fixture, keeping its span and
-- all later changes. Every start now fails before the invalid second row.
def wrongStart : Envelope :=
  match late.rows with
  | [] => late
  | r :: rs =>
    let wrong := fun c : Change => match c.value with
      | .mk _ span => {c with value := .mk (.int 9) span}
    {late with rows := {r with changes := r.changes.map wrong} :: rs}

def emptyFirst (e : Envelope) : Bool :=
  match prepare component "component_ok" {e with rows := e.rows.take 1} with
  | .ok plan => !plan.program.starts.isEmpty &&
      plan.program.starts.all fun s => !candidate plan.program plan.tests [s]
  | .error _ => false

theorem validate_tail :
    emptyFirst wrongStart = true ∧ refused wrongStart .bounds = true ∧
    fixed wrongStart = .unsupported .bounds := by decide +kernel

-- An edge satisfying the changes can still enter a state with a diagnostic.
def unsafeJump : Bool :=
  match prepare component "component_bad" componentBad with
  | .ok plan =>
    let p := plan.program
    match p.starts with
    | [s] =>
      (p.edges s).any fun t =>
        let run := [s, t]
        (match p.diagnostic t with | .ok (some (.predicateFalse _)) => true | _ => false) &&
        aligned (fun (row : List (V → Bool)) v => row.all (· v)) plan.tests run &&
          !candidate p plan.tests run &&
          decide (check component "component_bad" componentBad run = .illegal)
    | _ => false
  | _ => false

theorem invariant_matters : unsafeJump = true := by decide +kernel

def mixed : Envelope := changes% "mixed.changes.json"
def shortTuple : Envelope := changes% "short.changes.json"

def branchChecks : Bool :=
  match prepare forked "forked" mixed, prepare forked "forked" shortTuple,
      mixed.rows, shortTuple.rows with
  | .ok plan, .error .arity, [a, b], [r] =>
    let p := plan.program
    let layout := plan.layout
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
        runs.all (fun run => !candidate p plan.tests run) &&
        runs.all (fun run => match check forked "forked" mixed run with
          | .differs _ => true
          | _ => false) &&
        zipOK && decide (check forked "forked" shortTuple [s] = .unsupported .arity)
    | _ => false
  | _, _, _, _ => false

theorem forked_rows : branchChecks = true := by decide +kernel

-- At the capture boundary compare against the original ordered JSON.
-- Membership alone accepts both corruptions. These checks run before
-- acceptance and supply no proof terms to the kernel.
open Lean in
run_cmd do
  let .ok j := Json.parse (← IO.FS.readFile "multi.changes.json") | throwError "bad multi"
  let .ok e := Wire.decode j | throwError "multi failed to decode"
  let .ok plan := readPlan component "component_ok" j | throwError "multi plan refused"
  unless Wire.encode plan.envelope == j do throwError "plan lost ordered changes"
  let .ok conflict := Json.parse (← IO.FS.readFile "overlap.changes.json")
    | throwError "bad overlap"
  let .error (.unsupported .overlap) := readPlan component "component_ok" conflict
    | throwError "overlap reached comparison"
  -- The weak Boolean comparison is false for both. At the wire boundary
  -- only the wrong literal may yield a plan for candidate comparison.
  let .ok expr := Json.parse (← IO.FS.readFile "projection.changes.json")
    | throwError "bad projection"
  let .error (.unsupported .expression) := readPlan component "component_ok" expr
    | throwError "unsupported projection reached comparison"
  let .ok wrong := Json.parse (← IO.FS.readFile "component_bad.changes.json")
    | throwError "bad component input"
  let .ok mismatch := readPlan component "component_ok" wrong
    | throwError "wrong literal rejected during preparation"
  if candidate mismatch.program mismatch.tests actual then throwError "wrong literal matched"
  let .differs ⟨2, "n", 1, 2, 1⟩ := fixed mismatch.envelope
    | throwError "lost component mismatch"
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
    let .error (.malformed _) := readPlan component "component_ok" item
      | throwError "missing malformed diagnostic"
    pure ()
  logInfo "ordered comparison and malformed wire controls passed"

open Lean in
run_cmd do
  for root in [``layout_bound, ``row_sound, ``prepare_sound, ``readPlan_sound, ``agrees_sound,
      ``prepared_agrees, ``readPlan_agrees, ``conflict_discriminator, ``prepared_reports,
      ``invalid_before_comparison,
      ``discarded_writes, ``validate_tail, ``swap_observations, ``ordinary_agreement,
      ``positions, ``unsupported_rows, ``invariant_matters, ``forked_rows] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceChanges.Controls
