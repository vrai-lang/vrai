import B0V1LegacyControl
import B0V1Inventory
import B0V1PacketControls

/-! Out-of-band comparison. Importing the reference here cannot make it
    part of the compiled graph of either subject. -/
namespace F0029.B0.V1.Inventory
open Lean

/-- Compare exact definition bodies modulo the generated local names of
    the declaration itself (for example the match compiler's helper).
    A positive match needs review, and a miss says nothing about rewrites. -/
private def relative (n : Name) (e : Expr) : Expr :=
  e.replace fun
    | .const k us => if n.isPrefixOf k then some (.const (k.replacePrefix n `self) us) else none
    | _ => none

def copiesOf (env : Environment) (root reference : Name) : Inspect (Array Name) := do
  let some (.defnInfo r) := env.find? reference | throwError "expected definition {reference}"
  let expected := relative reference r.value
  let mut copies := #[]
  for n in (← constants env root).toList do
    let some (.defnInfo d) := env.find? n | continue
    if d.type == r.type && relative n d.value == expected then copies := copies.push n
  return copies

set_option maxHeartbeats 64000000
run_cmd do
  -- The two dependency checks alone must miss the deliberate copy.
  requireClean ``Control.copied "copy"
  let env ← getEnv
  let ref := ``Pipeline.Surface.Tr.stateless
  let (unused,imported) ← inspect ``Control.unused "unused"
  unless unused.isEmpty && imported.contains `Pipeline.Surface.Tr.Model do
    throwError "unused import control failed"
  let (used,_) ← inspect ``Control.used "used"
  unless used.contains ref do throwError "missed legacy dependency through proof and body"
  let hits ← copiesOf env ``Control.copied ref
  unless hits == #[``Control.renamed] do throwError "missed copied body: {hits}"
  let suspect ← copiesOf env ``RustSearch.Run.verified ref
  unless suspect.isEmpty do throwError "copied legacy body in packet proof: {suspect}"
  logInfo m!"copied body detected in proof closure: {hits}"
end F0029.B0.V1.Inventory
