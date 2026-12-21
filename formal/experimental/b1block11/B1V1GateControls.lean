import B1V1Verify
import B1V1Controls

namespace B1.V1.Scheduled.GateControls
open F0029.RustSearch

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option pp.maxSteps 150

-- Retain the same test digest on purpose. There is no second VM run.
-- Recompute the proposal from the mutated rows on each independent read.
private def orbitInput : IO String := IO.FS.readFile "captures/orbit/matrix-packet.json"

private def reverseRead : IO String := do
  let raw ← IO.ofExcept (Lean.Json.parse (← orbitInput))
  let xs ← IO.ofExcept (raw.getObjValAs? (Array Lean.Json) "cover")
  return (raw.setObjVal! "cover" (.arr xs.reverse)).compress

elab "reverseRead%" : term => quoteWrapper Pins.rotor reverseRead

-- The same decoded JSON at two different text inputs. Even if every
-- typed projection agrees, the second read must retain the whole input.
elab "paddedRead%" : term => quoteWrapper Pins.rotor (do return " " ++ (← orbitInput))

def padded := paddedRead%

theorem textOnly : padded.toWrapper = Sample.rotor.toWrapper ∧
    ¬ Verified Pins.rotor Sample.rotor padded := by
  refine ⟨by kernel_rfl,fun h => ?_⟩
  exact (by decide +kernel : padded.raw ≠ Sample.rotor.raw) (congrArg WireRead.raw h.same)

def firstRev := reverseRead%
def secondRev := reverseRead%

private def rows (w : WireRead) : List SpockIR.Val :=
  match w.packet.answer with
  | .closure xs => xs
  | _ => []

theorem reverseValid :
    Verified Pins.rotor firstRev secondRev :=
  Kernel.establish (by decide +kernel) (by kernel_rfl) Run.rotorPlain

theorem permuted :
    rows secondRev = (rows Sample.rotor).reverse ∧
    rows secondRev ≠ rows Sample.rotor ∧
    secondRev.result = Sample.rotor.result ∧
    secondRev.capture = Sample.rotor.capture :=
  ⟨by decide +kernel,by decide +kernel,by kernel_rfl,by kernel_rfl⟩

-- Each order works separately. A sorted index or a summary check alone
-- would miss the difference between these two packets.
theorem noCross :
    ¬ Verified Pins.rotor Sample.rotor secondRev ∧
    ¬ Verified Pins.rotor firstRev Run.rotor := by
  refine ⟨fun h => permuted.2.1 (congrArg rows h.same),fun h => ?_⟩
  exact permuted.2.1 (congrArg rows
    (reverseValid.same.trans (h.same.symm.trans Run.verified.2.2.same)))

def edited := {Run.rotor with capture := Sample.marker 'a'}

theorem captureOnly :
    edited.confirmed Pins.rotor = true ∧
    (edited.packet,edited.result) = (Sample.rotor.packet,Sample.rotor.result) ∧
    ¬ Verified Pins.rotor Sample.rotor edited := by
  refine ⟨by decide +kernel,by kernel_rfl,fun h => ?_⟩
  exact (by decide +kernel : edited.capture ≠ Sample.rotor.capture)
    (congrArg (·.capture) h.same)

private def reason (expected : CertifiedRun.Identity) (w : WireRead) (p : Packet) : String :=
  match layoutOf w.packet with
  | none => "no layout"
  | some l => Sample.reason (components expected w.toRetained p l)

def counted := {Run.rotor with
  packet := {Run.rotor.packet with distinct := 4}, result := .closure 4}

theorem countChanged :
    counted.capture = Sample.rotor.capture ∧ rows counted = rows Sample.rotor ∧
    reason Pins.rotor Run.rotor counted.packet = "cover shape, comparison or closure" ∧
    counted.confirmed Pins.rotor = false :=
  ⟨by kernel_rfl,by kernel_rfl,by decide +kernel,by decide +kernel⟩

private def changeStatus (expected : CertifiedRun.Identity) (w : WireRead) (exit : Nat)
    (origin : Option CertifiedRun.Identity) :=
  reason expected w {w.packet with observed := {w.packet.observed with exit,origin}}

theorem observations :
    changeStatus Pins.rotor Run.rotor 0 (some Run.rotor.packet.id) = "strict observation" ∧
    changeStatus Pins.rotor Run.rotor 12 (some Run.rotor.packet.id) = "strict observation" ∧
    changeStatus Pins.die Run.die 0 none = "strict observation" ∧
    changeStatus Pins.rotor Run.rotor 11 none = "strict observation" ∧
    changeStatus Pins.die Run.die 11 (some Run.die.packet.id) = "strict observation" :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem crossedReports :
    ({Run.rotor with result := Run.die.result} : WireRead).confirmed Pins.rotor = false ∧
    ({Run.die with result := Run.rotor.result} : WireRead).confirmed Pins.die = false ∧
    Run.meter.confirmed Pins.rotor = false :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem order :
    reason Pins.rotor Run.rotor (Sample.nested Run.rotor.packet) = "nested action continuation (#608)" ∧
    reason Pins.die Run.die (Sample.nested Run.die.packet) = "nested action continuation (#608)" :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem finalConflict :
    Sample.finalExpansion Sample.conflict = some none ∧
    Sample.reason (Sample.result Sample.conflict) = "no final invariant failure" :=
  ⟨Sample.finalStates.2.2,Sample.refused.1⟩

-- These combinations cannot be represented by Answer. Reject them
-- before projecting to that type, including rows that would be dropped.
#eval do
  let read := fun (dir : String) => do
    IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"captures/{dir}/matrix-packet.json"))
  let safe ← read "orbit"
  let named ← read "die_hard"
  let xs ← IO.ofExcept (safe.getObjVal? "cover")
  let ys ← IO.ofExcept (named.getObjVal? "rows")
  let id ← IO.ofExcept (safe.getObjVal? "requested")
  for (raw,expected) in [
      (safe.setObjVal! "contract" (.str "vrai.b0-source/1"),"wrong B1 contract"),
      (named.setObjVal! "contract" (.str "vrai.recording/1"),"wrong B1 contract"),
      (named.setObjVal! "schema" (.str "vrai.rust-search/1"),"wrong packet schema"),
      (safe.setObjVal! "rows" xs,"mixed closure"),
      (safe.setObjVal! "name" (.str "foreign"),"mixed closure"),
      (safe.setObjVal! "origin" id,"mixed closure"),
      (named.setObjVal! "cover" ys,"mixed or unbound trace"),
      (named.setObjVal! "origin" .null,"mixed or unbound trace"),
      (safe.setObjVal! "exit" (Lean.toJson (11 : Nat)),"unsupported kind or exit")] do
    let actual := Sample.reason (Matrix.decodeWire raw)
    unless actual == expected do throw (IO.userError s!"expected {expected}, got {actual}")

  -- Consistently changing both identity copies used to pass the old
  -- self-pin. The packet remains internally coherent.
  let swapped := id.setObjVal! "run" (.str (Sample.marker 'c'))
  let crossed := (safe.setObjVal! "requested" swapped).setObjVal! "observed" swapped
  let foreign ← IO.ofExcept (Lean.fromJson? (α := CertifiedRun.Identity) swapped)
  let _ ← IO.ofExcept (Matrix.read foreign crossed.compress)
  unless Sample.reason (Matrix.read Pins.rotor crossed.compress) == "strict observation" do
    throw (IO.userError "accepted consistent nonce substitution")
  let .obj fields := safe | throw (IO.userError "expected packet object")
  for field in ["contract","capture","settings","origin","mandatory","observed"] do
    unless (Matrix.decodeWire (.obj (fields.erase field))).toOption.isNone do
      throw (IO.userError s!"accepted missing {field}")
  let extra := safe.setObjVal! "layout" .null
  unless Sample.reason (Matrix.read Pins.rotor extra.compress) == "fixture shape or settings" do
    throw (IO.userError "unretained envelope member")
  let duplicate := "{\"contract\":\"vrai.b1-source/1\"," ++ (safe.compress.drop 1).toString
  unless (Sample.reason (Matrix.read Pins.rotor duplicate)).contains "duplicate object key" do
    throw (IO.userError "duplicate contract")
  let normalized ← IO.ofExcept (Matrix.read Pins.rotor safe.compress)
  unless normalized.raw == safe.compress do throw (IO.userError "lost packet text")

-- Same two kernel comparisons as the reviewed Cover.coreCheck.
-- This probes the index only, not a 24-state closure.
private def data : List TypedTLA.Val :=
  (List.range 24).reverse.map fun n => .int (Int.ofNat n)

theorem largeIndex :
    let sorted := F0029.RustSearch.ordered data
    let tree := Pipeline.Tree.ofList sorted
    tree.toList = sorted ∧ tree.toList.Perm data := by decide +kernel

#print axioms largeIndex
#print axioms noCross
#print axioms captureOnly
#print axioms countChanged
end B1.V1.Scheduled.GateControls
