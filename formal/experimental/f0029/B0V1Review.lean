import B0V1Reading
import B0V1Inventory

/-! Proposed #577 inventory, separate from the installed proof-term walk.
    Emit every project constant with its owner. Traverse declarations used
    by types and definitions but never follow a theorem's proof. -/
namespace F0029.B0.V1.Review
open Lean RustSearch

private def statement (env : Environment) (root : Name) :
    Inventory.Inspect (Array (String × String)) := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut rows := #[]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let m ← Inventory.owner env n
    if [`Init, `Std, `Lean].contains m.getRoot then continue
    if Inventory.legacy n || Inventory.legacy m then throwError "legacy dependency {n} in {root}"
    let some c := env.find? n | throwError "missing declaration {n}"
    rows := rows.push (n.toString,m.toString)
    let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    todo := deps.toList ++ todo
    if let .recInfo d := c then
      for r in d.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
    if let .ctorInfo d := c then todo := d.induct :: todo
    if let .inductInfo d := c then todo := d.ctors ++ d.all ++ todo
  return rows.qsort (fun a b => a.1 < b.1)

set_option maxHeartbeats 64000000
set_option Elab.async false
run_cmd do
  let env ← getEnv
  let mut rows := #[]
  for n in [``Run.verified, ``Run.sourceReading, ``Certifies.source, ``Certifies.agrees,
      ``Certifies.unique, ``complete, ``checkedPacket, ``attach, ``certify] do
    let some (.thmInfo thm) := env.find? n | throwError "expected theorem {n}"
    if n == ``Run.verified then
      unless thm.type.isAppOfArity ``CheckedPacket 3 &&
          thm.type.getAppArgs[0]!.isConstOf ``contract do
        throwError "expected unconditional checked packet for the source contract"
    if n == ``Run.sourceReading && !thm.type.isAppOfArity ``And 2 then
      throwError "expected unconditional source reading"
    let entries ← statement env n
    rows := rows.push (n.toString,entries)
    logInfo m!"{n}: {entries.size} statement declarations"
  IO.FS.writeFile "b0-review.json" (toJson rows).compress

end F0029.B0.V1.Review
