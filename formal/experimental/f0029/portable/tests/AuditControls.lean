import PortableAudit

open Lean Portable.Audit

private def reject (label reason : String) (action : IO Unit) : IO Unit := do
  try
    action
  catch e =>
    unless e.toString.startsWith reason do throw e
    IO.println s!"rejected {label}"
    return
  throw (IO.userError s!"unexpected acceptance {label}")

#eval show CoreM Unit from do
  let trusted := (← getEnv).toKernelEnv
  let env ← importModules #[{ module := `AuditFixtures }] {}
  let literal := fun root => statement trusted env root `F0029.Induction.Run.expectedExport false
  reject "empty roots" "empty audit roots" (replay trusted env [])
  reject "missing theorem" "expected theorem" (literal `AuditFixtures.absent)
  reject "definition as theorem" "expected theorem" (literal `AuditFixtures.proofSide)
  reject "proof-side alias" "forbidden statement dependency AuditFixtures.proofSide"
    (literal `AuditFixtures.disguised)
  reject "proof-side premise" "forbidden statement dependency AuditFixtures.proofSide"
    (literal `AuditFixtures.conditional)
  reject "additional premise" "wrong kernel statement" (literal `AuditFixtures.extra)
  reject "restricted family" "wrong kernel statement"
    (statement trusted env `AuditFixtures.restricted `F0029.Induction.Run.expectedFamily true)
  -- The statement is identical. Only a transitive proof check can reject this.
  literal `AuditFixtures.hidden
  -- Simulate a new edge inside an already permitted module (InductionSelect).
  let some c := env.find? `AuditFixtures.hidden | throwError "missing control"
  let reached ← closure env c.type.getUsedConstants.toList false
  reject "extra declaration in allowed module" "unreviewed statement declarations"
    (checkDependencies trusted env (reached.insert `F0029.Induction.Run.selected) false)
  reject "transitive axiom" "unapproved axiom AuditFixtures.planted"
    (replay trusted env [`AuditFixtures.hidden])
