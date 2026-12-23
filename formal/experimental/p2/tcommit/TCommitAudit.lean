import RustSearchVerify
import B0V1Inventory
import Lean.Util.CollectAxioms

namespace F0029.RustSearch.Run
open Lean TCommit.V1
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 32768

-- As in RustSearchStatements, follow declarations from the theorem type.
-- Include constructor fields (the proposition itself has only a sort as type).

private def statementModules (env : Environment) (type : Expr) :
    Elab.Command.CommandElabM (Array String) := do
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut todo := type.getUsedConstantsAsSet.toList
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | throwError "missing module for {n}"
    let m := env.header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean].contains m.getRoot then continue
    modules := modules.insert m
    let some c := env.find? n | throwError "missing declaration {n}"
    let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    todo := deps.toList ++ todo
    if let .recInfo d := c then
      for r in d.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
    if let .ctorInfo d := c then todo := d.induct :: todo
    if let .inductInfo d := c then todo := d.ctors ++ d.all ++ todo
  return (modules.toList.map Name.toString).toArray.qsort (· < ·)


private def allowed : Array String := #[
  "CertifiedRun.Order", "CertifiedRun.Transport", "Composed.Act", "RustSearchRows",
  "RustSearchTransport", "RustSearchValidation", "RustSearchVerify", "ScopeIdentity",
  "SemEval", "SemFrame", "SemObservation", "SemSystem", "SemValue", "SemVerdict",
  "SpockIR.Eval", "SpockIR.Syntax", "SpockIR.Value", "Surface.Syntax",
  "TCommitData", "TCommitStatement"]

private def pendingOnly (p : Json) : Bool :=
  p == Json.mkObj [("contract", .str contract), ("active", .arr #[]),
    ("pending",toJson [(``verified).toString])]

private def headline (type : Expr) : Bool := type.isAppOfArity ``Certifies 5

example : Certifies contract initial initial capture.1 capture.2 := verified

run_cmd do
  let env ← getEnv
  let some (.thmInfo info) := env.find? ``verified | throwError "missing issuance endpoint"
  let modules ← statementModules env info.type
  logInfo m!"statement modules: {modules}"
  unless headline info.type && modules == allowed do throwError "statement outside draft allowlist"
  let conditional := mkForall `h .default
    (mkApp2 (mkConst ``F0029.MapRows.Structural) (mkConst ``F0029.MapRows.pkt)
      (mkApp (mkConst ``Result.closure) (mkNatLit 34))) info.type
  let extra ← statementModules env conditional
  unless !headline conditional && extra.contains "MapEstablished" && extra != allowed do
    throwError "proof premise or unauthorized module accepted"
  let policy ← IO.ofExcept (Json.parse (← IO.FS.readFile "policy.json"))
  if (← IO.getEnv "VRAI_TCOMMIT_INSTALLED") == some "1" then
    let signed := Json.mkObj [("contract", .str contract), ("pending", .arr #[]),
      ("active", toJson [(``verified).toString]),
      ("signedAt", .str "e890ad778f0d0f4913107b77cbffb322f897fe8d")]
    unless policy == signed do throwError "expected signed tcommit endpoint"
  else unless pendingOnly policy do throwError "expected only the pending tcommit endpoint"
  let axs ← collectAxioms ``verified
  unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
    throwError "unexpected issuance axiom"
  B0.V1.Inventory.requireClean ``verified "issuance"
  IO.FS.writeFile "statement.json" (toJson modules).compress
  IO.FS.writeFile "proposal.json" ((response capture.1 capture.2).setObjVal! "contract" (.str contract)).compress
end F0029.RustSearch.Run
