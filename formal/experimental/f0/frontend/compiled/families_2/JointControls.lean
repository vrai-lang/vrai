import JointAdapters
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Joint.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``checkStep_sound, ``ComposeMap.checkCompose_sound,
      ``StepBehavior.check_sound, ``checkRefinement_sound, ``checked_proposal,
      ``Routing.route_sound, ``Temporal.checkTemporalHold_sound,
      ``Temporal.checkTemporalLoop_sound, ``checkBehavior_sound, ``checkBranch_sound,
      ``PastMemo.checkPast_sound] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected axioms {root} {axs.toList}"
    logInfo m!"ROOT {root} {axs.toList}"

def load (file m : String) : IO Surface.Graph := do
  let raw ← IO.FS.readFile ("graphs/" ++ file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  unless g.entry == file && g.models.contains m && g.lowered.lookup m == some none do
    throw (.userError s!"export mismatch {file} {m} {repr (g.lowered.lookup m)}")
  return g

def refuse (g : Surface.Graph) (m label : String) (b : ByteArray) (why : String) : IO Unit := do
  match replayBytes g m b with
  | .ok _ => throw (.userError s!"WRONG accepted {label} {m}")
  | .error e =>
    unless e == why do throw (.userError s!"{label} {m} expected {why}, got {e}")
    IO.println s!"NEG {label} {m} {e}"

-- Alter well-framed evidence. A format error cannot satisfy these controls.
def stale (g : Surface.Graph) (m : String) (kind : Kind) (b : ByteArray) : IO Unit := do
  match kind with
  | .step =>
    let (l, e) ← IO.ofExcept (decodeStep b)
    let changed ← IO.ofExcept (encodeStep { l with position := l.position + 1 } e)
    refuse g m "listing" changed (reprStr StepError.staleListing)
    refuse g m "utf8" ⟨#[10, 0, 1, 1, 255]⟩ "utf8"
  | .compose =>
    let e ← IO.ofExcept (decodeCompose b)
    let binding : Handle.Binding := ⟨"", "", 0⟩
    let changed ← IO.ofExcept (encodeCompose { e with bindings := binding :: e.bindings })
    refuse g m "bindings" changed (reprStr ComposeMap.Reason.bindings)
    refuse g m "vector" ⟨#[11, 129, 32]⟩ "length"
  | .refine =>
    let (_, e) ← IO.ofExcept (decodeRefine b)
    let changed ← IO.ofExcept (encodeRefine [] e)
    refuse g m "request" changed (reprStr RefinementError.binding)
    refuse g m "integer" ⟨#[12, 128, 0]⟩ "noncanonical"
  | .duties =>
    let e ← IO.ofExcept (decodeDuties b)
    let changed ← IO.ofExcept (encodeDuties { e with products := [] })
    refuse g m "product" changed (reprStr StepBehavior.Reason.missing)
    refuse g m "option" ⟨#[13, 0, 2]⟩ "option tag"

-- Dispatch and replay never receive the expected result.
def measure (id prior file m code stock : String) : IO (Except String JointAnswer) := do
  let g ← load file m
  let label := s!"{id} {m} stock={code}/{stock} prior={prior}"
  let start ← IO.monoMsNow
  let k ← IO.ofExcept (select g m)
  unless k.name == prior || (prior == "FairRefine" && k == .refine) do
    throw (.userError s!"unexpected dispatch {label} selected={k.name}")
  match produce g m with
  | .error why =>
    IO.println s!"SIDE {label} selected={k.name} REFUSED {why}"
    return .error why
  | .ok b =>
    let mid ← IO.monoMsNow
    let result := replayBytes g m b
    let stop ← IO.monoMsNow
    let label := s!"{label} selected={k.name} bytes={b.size} produce_ms={mid-start} check_ms={stop-mid}"
    match result with
    | .error why =>
      IO.println s!"SIDE {label} REFUSED check {why}"
      return .error ("check " ++ why)
    | .ok got =>
      if k == .step then
        let (l, e) ← IO.ofExcept (decodeStep b)
        match checkStep g m limits.states l e, got, stock with
        | .accepted .Full _ .safe, .fullHolds, "ok"
        | .accepted .Full _ (.stepViolation ..), .fullRefuted, "step_property"
        | .accepted .Full _ (.violation ..), .fullRefuted, "invariant" => pure ()
        -- Boundary fixtures have a single written duty. In snapshot_order
        -- Program.slots puts the Revision range check before its invariant.
        | .accepted (.Projected ("expect", i) []) _ (.stepViolation _ (.stepPropertyFalse 0)),
            .projectedRefuted j, "step_property"
        | .accepted (.Projected ("expect", i) []) _ (.violation _ (.predicateFalse 1)),
            .projectedRefuted j, "invariant" =>
          unless i == j do throw (.userError s!"shifted projection {label}")
        | _, _, _ => throw (.userError s!"WRONG step scope or outcome {label} {repr got}")
      IO.println s!"SIDE {label} ANSWER {repr got}"
      refuse g m "cut" (b.extract 0 (b.size - 1)) "truncated"
      refuse g m "suffix" (b.push 0) "trailing"
      refuse g m "family" ((ByteArray.empty.push 255) ++ b.extract 1 b.size) "family"
      let cap := Temporal.maxBytes
      refuse g m "oversized" ⟨Array.replicate (cap + 1) 0⟩ s!"bytes {cap+1} > {cap}"
      stale g m k b
      return .ok got

def side (id prior file m code stock : String) : IO Bool := do
  let want : JointAnswer ← match code, stock with
    | "0", "ok" => pure .fullHolds
    | "1", "invariant" | "1", "step_property" | "1", "property" => pure .fullRefuted
    | _, _ => throw (.userError "stock result")
  match ← measure id prior file m code stock with
  | .error _ => return false
  | .ok got =>
    unless got == want do throw (.userError s!"WRONG {id} {m} expected {repr want}, got {repr got}")
    return true

def rows (f : String) : IO (List String) := do
  return (← IO.FS.readFile f).trimAscii.toString.splitOn "\n"

-- Baseline and replacement run the same family selectors, producers
-- and byte checkers. Only the closed cover changes. The old run prints
-- its per-side results separately for an ordered diff by the recipe.
def previous : IO Unit := do
  for row in ← rows "expected.tsv" do
    let [id, _, f, m, code, _, f', m', code', _] := row.splitOn "\t"
      | throw (.userError "malformed part 1 row")
    for (file, model, status) in [(f, m, code), (f', m', code')] do
      let g ← load file model
      let result := (priorBytes g model).bind (Families.replayBytes g model)
      match result with
      | .error why => IO.println s!"REPLACED {id} {model} REFUSED {why}"
      | .ok got =>
        let want := if status == "0" then Families.Answer.holds else Families.Answer.refuted
        if got != want then throw (.userError s!"WRONG {id} {model} {repr got}")
        IO.println s!"REPLACED {id} {model} RIGHT {repr got}"


def run : IO Unit := do
  let mut pairs := 0
  let mut right := 0
  for row in ← rows "joint.tsv" do
    let [id, prior, f, m, code, stock, f', m', code', stock'] := row.splitOn "\t"
      | throw (.userError "malformed language row")
    let a ← side id prior f m code stock
    let b ← side id prior f' m' code' stock'
    pairs := pairs + 1
    if a && b then
      right := right + 1
      IO.println s!"PAIR {id} RIGHT"
    else
      IO.println s!"PAIR {id} REFUSED"
      if pairs ≤ 2 then throw (.userError "checkpoint")
    if pairs == 2 then IO.println "CHECKPOINT step and compose"
  for row in ← rows "corpus.tsv" do
    let [id, prior, f, m, code, stock] := row.splitOn "\t"
      | throw (.userError "malformed corpus row")
    unless ← side id prior f m code stock do throw (.userError s!"corpus refused {id} {m}")
    IO.println s!"CORPUS {id} {m} RIGHT full"
  IO.println s!"JOINT pairs={pairs} right={right} refused={pairs-right} wrong=0"

def boundaries : IO Unit := do
  for row in ← rows "boundary.tsv" do
    let [id, prior, f, m, raw, stock, want] := row.splitOn "\t"
      | throw (.userError "malformed boundary row")
    let got ← measure id prior f m raw stock
    match want.splitOn "@", got with
    | ["expect", pos], .ok (.projectedRefuted i) =>
      unless pos.toNat? == some i && (stock == "step_property" || stock == "invariant") do
        throw (.userError s!"wrong projected result {m} {stock} expect@{i}")
      IO.println s!"BOUNDARY {id} {m} PROJECTED expect@{i}"
    | [_], .error reason =>
      unless reason == want do throw (.userError s!"{m} expected {want}, got {reason}")
      IO.println s!"BOUNDARY {id} {m} REFUSED {reason}"
    | _, _ => throw (.userError s!"WRONG {m} expected {want}, got {repr got}")

#eval do
  boundaries
  run
  previous

end F0.V11.Compiled.Joint.Controls
