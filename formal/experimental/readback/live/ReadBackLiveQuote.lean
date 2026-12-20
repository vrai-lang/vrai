import ReadBackDecode
import ReadBackChecked

/- The installed path has no input besides the private B3 packet. Reuse
   its exact decoder and the additional declaration sites from CP29. -/
namespace F0029.RustSearch.ReadBack.Live
open Lean

def readWire : IO (Packet × Keyed.ExtraSites) := do
  let bytes ← IO.FS.readFile "rust-run.json"
  IO.ofExcept (Json.parse bytes >>= withSites)

elab "currentWire%" : term => do
  return toExpr (← readWire)

/-- An untrusted proposal from the observed answer. The final theorem
    binds its kind, count, name, occurrence and physical slot. -/
def propose (p : Packet) : Result :=
  match p.answer with
  | .closure xs => .closure xs.length
  | .invariant name xs => .invariant name 0 0 xs.length

end F0029.RustSearch.ReadBack.Live
