import B1SafeCover
import RustSearchQuotation

namespace B1.V1.Scheduled.Cover.Examples
open F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 100

-- Fixture quotation only. The raw cover comes directly from the VM
-- frontier events. Reuse the shared reader, with no source row file.
elab "bufferVM%" : term => do
  let json := fun (file : String) => do
    IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"buffer/{file}.json"))
  let g ← IO.ofExcept (Surface.decodeGraph (← json "graph"))
  let p ← IO.ofExcept (SpockIR.decodeProgram (← json "ir"))
  let xs ← IO.ofExcept (CertifiedRun.readRows p (← json "cover") "cover")
  let result ← json "result"
  let distinct ← IO.ofExcept (result.getObjValAs? Nat "distinct")
  unless (← json "settings") == RustSearch.settings &&
      (← IO.ofExcept (result.getObjVal? "outcome")) == Lean.Json.mkObj [("kind",.str "ok")] do
    throwError "expected an ordinary successful VM run"
  return Lean.toExpr (g,p,xs,distinct)

def observed := bufferVM%
def graph := observed.1
def program := observed.2.1
def rows := observed.2.2.1
def count := observed.2.2.2

-- Only these options are synthetic. They exercise the classification
-- interface. They are not presented as the observed process arguments.
def call : _root_.Scope.Invocation :=
  ⟨"buffer",[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model","buffer"),("root",".")]⟩

def admission := (admit graph call).get (by decide +kernel)
def loaded := (SpockIR.Ctx.load program).toOption.get (by decide +kernel)

theorem load : SpockIR.Ctx.load program = .ok loaded := by rfl'

theorem buffer : count = 3 ∧ Evidence admission program loaded rows count :=
  ⟨by decide +kernel,checked load (by decide +kernel)⟩

-- Cover order is immaterial. Both projections use this reordered list
-- and the tree still contains exactly the projected values.
theorem permuted : rows.reverse ≠ rows ∧ Evidence admission program loaded rows.reverse count :=
  ⟨by decide +kernel,checked load (by decide +kernel)⟩

#print axioms buffer
#print axioms permuted
end B1.V1.Scheduled.Cover.Examples
