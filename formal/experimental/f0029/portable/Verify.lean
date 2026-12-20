import PortableAudit
import ReviewedInput

open Lean Portable Portable.Audit

-- All names here come from the independent verifier, never from report data.
#eval show CoreM Unit from do
  let trusted := (← getEnv).toKernelEnv
  let env ← importModules #[{ module := `ReviewedEndpoints }] {}
  let full := fun n => Name.append `F0029.Induction.Run n
  let family := full policy.familyRoot.toName
  statement trusted env (full `checkedExport) (full `expectedExport) false
  statement trusted env family (full `expectedFamily) true
  let roots := [`checkedExport, `slotAgreement, `portableAnchor, `agreedEverySize,
    `reported, `count, `names] ++ policy.additionalRoots
  replay trusted env (family :: roots.map full)
  IO.println s!"verified {policy.entry} {policy.model} {policy.carrier} every positive N"
