import Release
import GradeStatementV11

/-! Run in a fresh module importing the completed audit. No proposal reads the grade. -/
namespace GradeRelease
open Lean Elab GradeStatementV11

deriving instance ToExpr for Signal
deriving instance ToExpr for Kind
deriving instance ToExpr for Target
deriving instance ToExpr for Grade

instance : ToJson Kind where
  toJson
    | .ok => "ok"
    | .deadlock => "deadlock"
    | .invariant => "invariant"
    | .stepProperty => "step_property"
    | .property => "property"
    | .assumption => "assumption"

deriving instance ToJson for Target
deriving instance ToJson for Grade

def observation : IO Signal := do
  if (← Report.statement) == .assumptions then return assumed (← Report.assumeOutcome)
  return match (← Report.shown).1 with
    | none => .ok
    | some (.state f) => state f
    | some (.step f) => edge f
    | some (.property k) => .property k
    | _ => .error

def proposed : IO (Option Grade) := do
  let g ← if (← Report.expanded).isSome then
      IO.ofExcept (Json.parse (← IO.FS.readFile "original.json") >>= Surface.decodeGraph)
    else Report.source
  let xs ← if (← Report.statement) == .assumptions then
      pure (AssumeStatementV11.uncovered (← Report.assumed))
    else do
      let scope ← Report.claimed
      if (← Report.hiddenRoles scope).isSome || (← Report.continuation scope).isSome then
        return none
      pure (← Report.settled scope).omitted
  return compareTest g (← Report.model) xs (← observation)

elab "signal%" : term => return toExpr (← observation)
elab "comparison%" : term => do
  let some grade ← proposed | throwError "no test grade"
  return toExpr grade

elab "grade% " job:ident : command => do
  let statement ← Report.statement
  let some ctor := (match statement with
    | .source => some ``Raw.source
    | .step => some ``Raw.step
    | .refine => some ``Raw.refine
    | .temporal => some ``Raw.temporal
    | .past => some ``Raw.past
    | .branch => some ``Raw.branch
    | .confined => some ``Raw.confined
    | .assumptions => some ``Raw.assumptions
    | _ => none) | return
  let some grade ← proposed | return
  let raw ← `($(mkIdent ctor) $job)
  let (graph, proof) ← if (← Report.expanded).isSome then do
      pure (← `(inputGraph% "original.json"),
        ← `(Raw.expanded (listed := inductiveListing%) (read := inputGraph% "graph.json")
           (inner := SourceDraft.Scope.omitted scope%) kernel_rfl% kernel_rfl% $raw))
    else pure (← `(inputGraph% "graph.json"), raw)
  let (xs, ks) ← if statement == .assumptions then pure (← `(uncovered%), ← `([]))
    else pure (← `(SourceDraft.Scope.omitted sourceScope%), ← `(sourceSlots%))
  let name := mkIdent `Job.graded
  Command.elabCommand (← `(command|
    theorem $name:ident : GradeStatementV11.Claim $graph modelName% $xs $ks signal% comparison% :=
      GradeStatementV11.certify $proof kernel_rfl%))
  let some (.thmInfo info) := (← getEnv).find? name.getId | throwError "missing grade"
  unless info.type.getAppFn.constName? == some ``GradeStatementV11.Claim &&
      info.value.getUsedConstants.contains job.getId &&
      info.value.getUsedConstants.contains ctor do throwError "grade without its raw proof"
  for ax in ← collectAxioms name.getId do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  Release.audit ``GradeStatementV11.certify [``compareTest, ``Raw, ``F0.V11.canonical] []
  let slot : Option Nat := match ← observation with
    | .predicate i | .step i | .assumption i => some i
    | _ => none
  IO.FS.writeFile "grade.json" (Json.mkObj [
    ("request", ← IO.FS.readFile "request"), ("statement", "GradeStatementV11.Claim"),
    ("slot", toJson slot), ("grade", toJson grade)]).compress

end GradeRelease
