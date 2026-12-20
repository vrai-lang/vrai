import PortableAudit

open Lean Portable.Audit

#eval show CoreM Unit from do
  let trusted := (← getEnv).toKernelEnv
  let env ← importModules #[{ module := `PortablePublish }] {}
  statement trusted env `F0029.Induction.Run.checkedExport `F0029.Induction.Run.expectedExport false
  statement trusted env `F0029.Induction.Run.checkedPublish `F0029.Induction.Run.expectedPublish true
  replay trusted env [`F0029.Induction.Run.checkedExport, `F0029.Induction.Run.checkedPublish,
    `F0029.Induction.Run.slotAgreement, `F0029.Induction.Run.originalRequest]
