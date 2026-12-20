import ReadBackBoundary
import Lean.Util.CollectAxioms

namespace F0029.RustSearch.ReadBack

open Lean in
def audit (decls : List Name) : Elab.Command.CommandElabM Unit := do
  for decl in decls do
    let axs ← collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "unapproved dependency in {decl}: {axs}"
    IO.println s!"audited {decl} {axs}"

/- Check the transitive environment before introducing packet fixtures. -/
run_cmd do
  let names := (← Lean.getEnv).header.moduleNames.map (·.toString)
  for mod in names do
    if mod.startsWith "ReadBack" && !["ReadBackRoute", "ReadBackSource",
        "ReadBackIR", "ReadBackRows", "ReadBackBoundary"].contains mod ||
        mod.startsWith "Sem" && !["SemObservation", "SemValue", "SemFrame", "SemEval",
        "SemSystem", "SemCheck", "SemVerdict", "SemDomain", "SemOutcome", "SemEngine",
        "SemEffectTransfer"].contains mod ||
        mod.startsWith "RustSearch" && !["RustSearch", "RustSearchIR", "RustSearchRows",
        "RustSearchPacket", "RustSearchLinks", "RustSearchReceipt"].contains mod then
      throwError "unexpected review dependency {mod}"
  audit [``deterministic, ``exclusive, ``source_checked, ``Admission.aligned,
    ``plain_iff, ``no_retry, ``keyed_iff, ``disjoint, ``preserve, ``plain_receipt,
    ``Recorded.excludes_links, ``Admission.transfer, ``SourceSem.EffectTransfer.transfer_safe,
    ``Links.restrictions, ``Established.receipt, ``ReceiptFor.source, ``ReceiptFor.result_eq]

end F0029.RustSearch.ReadBack
