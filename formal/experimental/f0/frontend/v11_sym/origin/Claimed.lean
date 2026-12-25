import SymAudit
import SourceStatementV11
import StepStatementV11
import RefineStatementV11

/-!
# What an audited root claims

The proposer says of itself whether its proof is full. This reads it from the type of the root, which the kernel has
checked: `Describes` ties the scope and the constraints of a claim to its source, so neither can be left out there.
The answer is one line of JSON behind the word CLAIM. Then the ordinary audit runs.
-/

open Lean Meta F0029.B0.V1.Inventory

namespace Origin

/-- The claims whose scope says all that they leave out. -/
def followed : List Name := [`SourceStatementV11.Claim, `StepStatementV11.Claim, `RefineStatementV11.Claim]

/-- The arguments of a claim by the names of its binders. -/
def argument (e : Expr) : MetaM (Name → MetaM Expr) := do
  let .const n _ := e.getAppFn | throwError "no claim"
  let names ← forallTelescope (← getConstInfo n).type fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let args := e.getAppArgs
  unless args.size == names.size do throwError "{n} does not have all of its arguments"
  return fun name => match names.idxOf? name with
    | some i => pure args[i]!
    | none => throwError "{n} has no argument {name}"

def headOf (e : Expr) : MetaM Name := do
  let some n := (← whnfD e).getAppFn.constName? | throwError "a part of the claim is not known"
  return n

partial def listed (e : Expr) : MetaM (Array String) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return #[]
  unless e.isAppOfArity ``List.cons 3 do throwError "the constraints are no list"
  return #[toString (← ppExpr e.appFn!.appArg!)] ++ (← listed e.appArg!)

/-- The kind of the claim, what it leaves out and what it assumes. It has to be about `graph` and `model`, which
`audit.py` holds to the request, and its outcome has to be `safe`. -/
def claimOf (root : Name) : MetaM Json := do
  let type := (← getConstInfo root).type.consumeMData
  let kind := type.getAppFn.constName?.getD .anonymous
  unless followed.contains kind do throwError "{kind} is no claim that is followed here"
  let arg ← argument type
  for (part, name) in [(`g, `graph), (`m, `model)] do
    unless (← arg part).isConstOf name do throwError "the claim is not about {name}"
  let out ← headOf (← arg `out)
  unless out matches .str _ "safe" do throwError "the claim ends in {out}"
  let scope ← headOf (← arg `scope)
  let full := scope == ``SourceDraft.Scope.Full
  return .mkObj [("kind", kind.toString), ("scope", if full then "full" else "projected"),
    ("constraints", toJson (← listed (← arg `constraints)))]

/-- The module of the proof is loaded and never imported, so no notation or macro of it is in force here. -/
def auditOf (module root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  let here ← getEnv
  let env ← importModules (loadExts := false) #[{ module }, { module := `Claimed }] {}
  setEnv env
  try
    logInfo m!"CLAIM {(← Elab.Command.liftTermElabM (claimOf root)).compress}"
    auditSym root needs file
  finally setEnv here

end Origin
