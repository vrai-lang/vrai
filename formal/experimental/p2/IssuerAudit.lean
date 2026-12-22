import RustSearchVerify
import B0V1Inventory
import Lean.Util.CollectAxioms

namespace F0029.RustSearch.Run
open Lean Handshake.V1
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

-- Draft allowlist for the private endpoint. Compiler/library modules are
-- exempt only from this statement walk, never from the proof inventory.
private def allowed : Array String := #[
  "CertifiedRun.Order", "CertifiedRun.Transport", "IssuerData", "IssuerStatement",
  "RustSearchPacket", "RustSearchValidation", "RustSearchVerify", "ScopeIdentity",
  "SemEval", "SemFrame", "SemObservation", "SemSystem", "SemValue", "SemVerdict",
  "SpockIR.Syntax", "SpockIR.Value", "Surface.Syntax"]

private def pendingOnly (pending active : List String) : Bool :=
  pending == [(``verified).toString] && active.isEmpty

private def headline (type : Expr) : Bool := type.isAppOfArity ``Certifies 5

-- Require the actual endpoint, indices and result, beyond module membership.
example : Certifies contract initial initial capture.1 capture.2 := verified

#print axioms verified
run_cmd do
  let env ← getEnv
  let some (.thmInfo info) := env.find? ``verified | throwError "missing gate"
  let policy ← IO.ofExcept (Json.parse (← IO.FS.readFile "issuer-policy.json"))
  let pending ← IO.ofExcept (policy.getObjValAs? (List String) "pending")
  let active ← IO.ofExcept (policy.getObjValAs? (List String) "active")
  let tag ← IO.ofExcept (policy.getObjValAs? String "contract")
  unless tag == contract && pendingOnly pending active && headline info.type do
    throwError "expected one unconditional draft endpoint"
  let modules ← statementModules env info.type
  unless modules == allowed do throwError "statement drift: {modules}"
  let conditional := mkForall `h .default
    (mkConst ``B1.V1.Receiver.Terminal.Capture.Verified) info.type
  let extra ← statementModules env conditional
  unless !headline conditional && extra.contains "Crossing" && extra != allowed &&
      !pendingOnly [] [] && !pendingOnly pending pending do
    throwError "statement policy accepted a negative control"
  let axs ← collectAxioms ``verified
  unless axs.all (fun a => [``propext, ``Quot.sound, ``Classical.choice].contains a) do
    throwError "unexpected issuance axiom"
  logInfo m!"{modules.size} statement modules, policy controls passed"
  IO.FS.writeFile "statement.json" (toJson modules).compress
  B0.V1.Inventory.requireClean ``verified "issuance"

#eval IO.FS.writeFile "verified.json"
  ((response capture.1 capture.2).setObjVal! "contract" (.str contract)).compress
end F0029.RustSearch.Run
