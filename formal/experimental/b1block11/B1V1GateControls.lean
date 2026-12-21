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
private def reverseRead : IO Wrapper := do
  let raw ← IO.FS.readFile "captures/orbit/matrix-packet.json"
  let (e,p) ← IO.ofExcept (Lean.Json.parse raw >>= Matrix.decodeFixture)
  let .closure xs := p.answer | throw (IO.userError "expected cover")
  let q := {p with answer := .closure xs.reverse}
  let some l := layoutOf q | throw (IO.userError "missing source layout")
  IO.ofExcept (propose p.id e q l)

elab "reverseRead%" : term => quoteWrapper reverseRead

def firstRev := reverseRead%
def secondRev := reverseRead%

private def rows (w : Wrapper) : List SpockIR.Val :=
  match w.packet.answer with
  | .closure xs => xs
  | _ => []

theorem reverseValid :
    Verified Sample.rotor.packet.id firstRev secondRev :=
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
    ¬ Verified Sample.rotor.packet.id Sample.rotor secondRev ∧
    ¬ Verified Sample.rotor.packet.id firstRev Run.rotor := by
  refine ⟨fun h => permuted.2.1 (congrArg rows h.same),fun h => ?_⟩
  exact permuted.2.1 (congrArg rows
    (reverseValid.same.trans (h.same.symm.trans Run.verified.2.2.same)))

def edited := {Run.rotor with capture := Sample.marker 'a'}

theorem captureOnly :
    edited.confirmed Sample.rotor.packet.id = true ∧
    (edited.packet,edited.result) = (Sample.rotor.packet,Sample.rotor.result) ∧
    ¬ Verified Sample.rotor.packet.id Sample.rotor edited := by
  refine ⟨by decide +kernel,by kernel_rfl,fun h => ?_⟩
  exact (by decide +kernel : edited.capture ≠ Sample.rotor.capture)
    (congrArg (·.capture) h.same)

private def reason (w : Wrapper) (p : Packet) : String :=
  match layoutOf w.packet with
  | none => "no layout"
  | some l => Sample.reason (components w.packet.id w.toRetained p l)

def counted := {Run.rotor with
  packet := {Run.rotor.packet with distinct := 4}, result := .closure 4}

theorem countChanged :
    counted.capture = Sample.rotor.capture ∧ rows counted = rows Sample.rotor ∧
    reason Run.rotor counted.packet = "cover shape, comparison or closure" ∧
    counted.confirmed Sample.rotor.packet.id = false :=
  ⟨by kernel_rfl,by kernel_rfl,by decide +kernel,by decide +kernel⟩

private def changeStatus (w : Wrapper) (exit : Nat)
    (origin : Option CertifiedRun.Identity) :=
  reason w {w.packet with observed := {w.packet.observed with exit,origin}}

theorem observations :
    changeStatus Run.rotor 0 (some Run.rotor.packet.id) = "strict observation" ∧
    changeStatus Run.rotor 12 (some Run.rotor.packet.id) = "strict observation" ∧
    changeStatus Run.die 0 none = "strict observation" ∧
    changeStatus Run.rotor 11 none = "strict observation" ∧
    changeStatus Run.die 11 (some Run.die.packet.id) = "strict observation" :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem crossedReports :
    ({Run.rotor with result := Run.die.result} : Wrapper).confirmed Sample.rotor.packet.id = false ∧
    ({Run.die with result := Run.rotor.result} : Wrapper).confirmed Sample.jugInput.packet.id = false ∧
    Run.meter.confirmed Sample.rotor.packet.id = false :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem order :
    reason Run.rotor (Sample.nested Run.rotor.packet) = "nested action continuation (#608)" ∧
    reason Run.die (Sample.nested Run.die.packet) = "nested action continuation (#608)" :=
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
      (safe.setObjVal! "rows" xs,"mixed closure"),
      (safe.setObjVal! "name" (.str "foreign"),"mixed closure"),
      (safe.setObjVal! "origin" id,"mixed closure"),
      (named.setObjVal! "cover" ys,"mixed or unbound trace"),
      (named.setObjVal! "origin" .null,"mixed or unbound trace"),
      (safe.setObjVal! "exit" (Lean.toJson (11 : Nat)),"unsupported kind or exit")] do
    let actual := Sample.reason (Matrix.decodeFixture raw)
    unless actual == expected do throw (IO.userError s!"expected {expected}, got {actual}")

#print axioms noCross
#print axioms captureOnly
#print axioms countChanged
end B1.V1.Scheduled.GateControls
