import B0V1Inventory
import Lean.Util.CollectAxioms

namespace ProofSource.Policy
open Lean F0029.B0.V1.Inventory

-- Seed with the public *type*, never the issuing proof. Follow bodies of
-- referenced definitions, including opaque bodies, recursors and mutual types.
def statement (root : Name) : Inspect (List String) := do
  let env ← getEnv
  let some (.thmInfo th) := env.find? root | throwError "missing theorem {root}"
  let mut nodes : NameSet := {}
  for seed in th.type.getUsedConstants do
    if !nodes.contains seed then
      for n in (← constants env seed).toList do nodes := nodes.insert n
  let mut modules : NameSet := {}
  for n in nodes.toList do modules := modules.insert (← owner env n)
  let names := (modules.toList.map Name.toString).mergeSort
  logInfo m!"STMT {root} {nodes.size} constants {names.length} modules"
  return names

def audit (root : Name) (stem : String) : Inspect Unit := do
  let names ← statement root
  IO.FS.writeFile (stem ++ ".modules") (String.intercalate "\n" names ++ "\n")
  let allowed := include_str "statement.modules"
  unless (String.intercalate "\n" names ++ "\n") == allowed do throwError "statement module mismatch {root}"
  let axs ← collectAxioms root
  unless axs.all (fun n => [``propext, ``Classical.choice, ``Quot.sound].contains n) do
    throwError "axiom policy {root}: {axs}"
  logInfo m!"AXIOMS {root} {axs}"
  requireClean root stem

-- Both roots are mandatory. No public headline is authorized by this pilot.
def check (pending : List Name) : Inspect Unit := do
  unless pending == [`ProofSource.Run.verified, `ProofSource.Run.sourceReading] do
    throwError "incomplete root policy"
  if (← getEnv).contains `ProofSource.Run.headline then throwError "premature headline"
  audit `ProofSource.Run.verified "verified"
  audit `ProofSource.Run.sourceReading "reading"
  IO.FS.writeFile "audit.ok" "verified sourceReading"

end ProofSource.Policy
