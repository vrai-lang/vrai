import RustSearchQuote
import ReadBackRoute

/- Test input only. Reuse the B3 decoder and quotation. No inspector, expected
   answer, preselected route or synthetic packet is part of the quotation. -/
namespace F0029.RustSearch.ReadBack.Tests
open Lean

elab "retained% " role:str : term => do
  let raw ← IO.FS.readFile (System.FilePath.mk role.getString / "rust-run.json")
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  return toExpr p

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def tail : Packet := retained% "tail"
def zero : Packet := retained% "zero"

def plan (p : Packet) := route p.graph p.id.model

theorem selected : plan tail = some (.keyed "Log" "Tail") ∧
    plan zero = some (.keyed "Log" "Zero") := by decide +kernel

theorem previous :
    plan (retained% "one_proc") = some .plain ∧
    plan (retained% "two_procs") = some .plain ∧
    plan (retained% "three_rms") = some .plain := by decide +kernel

end F0029.RustSearch.ReadBack.Tests
