import ReadBackReferences
import StatementAudit

/- Exercise #577's reference comparison and produce an inventory for the
   statement owner. This is intake only. No self-approved ledger entries. -/
namespace F0029.RustSearch.ReadBack
open Lean Elab Command F0029.StatementAudit

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def intake (more : List (Name × Name)) (wrong : Name × Name) : CommandElabM Unit := do
  let cases : List (Name × Name) := [
    (``Verified.receipt, ``ReadBackExpected.projection),
    (``verified_plain, ``ReadBackExpected.plain),
    (``verified_restrictions, ``ReadBackExpected.restrictions),
    (``verified_keyed, ``ReadBackExpected.exclusive),
    (``KeyedReceipt.both, ``ReadBackExpected.independent),
    (``RoutedReceipt.engine, ``ReadBackExpected.engine),
    (``RoutedReceipt.accepted, ``ReadBackExpected.accepted),
    (``RoutedReceipt.result_eq, ``ReadBackExpected.unique),
    (``RoutedReceipt.source, ``ReadBackExpected.source),
    (``RoutedReceipt.production, ``ReadBackExpected.production)] ++ more
  let lines ← liftTermElabM do
    let mut rows := #[]
    for (endpoint, ref) in cases do
      if let some reason ← referenceOK endpoint ref then throwError "{reason}"
      let axs ← Lean.collectAxioms endpoint
      unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
        throwError "unapproved dependency in {endpoint}"
      let fs ← inventory endpoint
      unless fs.any (·.startsWith "statement\t") do throwError "no statement for {endpoint}"
      if fs.any (·.startsWith "vacuous\t") then throwError "vacuous premise at {endpoint}"
      for row in fs do rows := rows.push s!"{endpoint}\t{row}"
    if (← referenceOK wrong.1 wrong.2).isNone then
      throwError "changed physical slot escaped the reference check"
    return rows
  IO.FS.writeFile "keyed-inventory.tsv" ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"PASS #577 intake {cases.length} reference types, {lines.size} findings for review"

end F0029.RustSearch.ReadBack
