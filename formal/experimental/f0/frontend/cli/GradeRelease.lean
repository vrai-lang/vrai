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
    | .emptyInit => "empty_init"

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

/-- A state proof can only contradict an empty expectation by proving
success. A match needs the separate initializer job below. -/
def forDriver (grade : Grade) : Option Grade :=
  if grade.actual.kind == .emptyInit then none
  else if grade.expected.kind == .emptyInit then
    if grade = ⟨grade.position, ⟨.emptyInit, none⟩, ⟨.ok, none⟩, none, none, false⟩ then some grade
    else none
  else some grade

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
  return (compareTest g (← Report.model) xs (← observation)).bind forDriver

elab "signal%" : term => return toExpr (← observation)
elab "comparison%" : term => do
  let some grade ← proposed | throwError "no test grade"
  return toExpr grade

/-- Check the named proof in the completed audit, before any output. -/
def auditGrade (name job ctor : Name) : Command.CommandElabM Unit := do
  let some (.thmInfo info) := (← getEnv).find? name | throwError "missing grade"
  unless info.type.getAppFn.constName? == some ``GradeStatementV11.Claim &&
      info.value.getUsedConstants.contains job &&
      info.value.getUsedConstants.contains ctor do throwError "grade without its raw proof"
  if ctor == ``Raw.emptyInit then
    let some (.thmInfo source) := (← getEnv).find? job | throwError "missing initializer theorem"
    let .app (.app cert raw) _ := info.value.consumeMData | throwError "expected direct comparison"
    unless source.type.getAppFn.constName? == some ``EmptyInitStatementV11.Claim &&
        cert.getAppFn.constName? == some ``GradeStatementV11.certify &&
        raw.getAppFn.constName? == some ``Raw.emptyInit &&
        raw.getAppArgs.back?.bind (·.constName?) == some job do
      throwError "wrong initializer proof"
    Release.audit job [``EmptyInitStatementV11.certify, ``EmptyInitStatementV11.Describes,
      ``EmptyInitStatementV11.loader, ``F0.V11.canonical, ``F0.V11.prepare, ``F0.V11.linkModel,
      ``F0.V11.assumptions, ``F0.V11.run, ``F0.V11.loadWith]
      [``SourceStatementV11.Claim, ``compareTest]
  for ax in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  Release.audit ``GradeStatementV11.certify [``compareTest, ``Raw, ``F0.V11.canonical] []

/-- Re-read the original input, without a state packet or an expanded graph.
The new theorem must type-check against this graph, model and exact scope. -/
private def initialComparison : IO (List SourceDraft.Setting × Grade) := do
  let graph ← Report.source
  let model ← Report.model
  let .ok (_, fs) := F0.V11.prepare graph model | throw (IO.userError "initializer scope")
  let some pos := EmptyInitStatementV11.expectPosition graph model
    | throw (IO.userError "initializer position")
  let some grade := compareTest graph model [("expect", pos)] .emptyInit
    | throw (IO.userError "no initializer comparison")
  return (SourceStatementV11.slots fs, grade)

elab "zeroFilters%" : term => return toExpr (← initialComparison).1
elab "zeroComparison%" : term => return toExpr (← initialComparison).2

elab "emptyGrade% " job:ident : command => do
  let (ks, grade) ← initialComparison
  let name := mkIdent `Job.graded
  Command.elabCommand (← `(command|
    theorem $name:ident : GradeStatementV11.Claim (inputGraph% "graph.json") modelName%
        [("expect", Grade.position zeroComparison%)] zeroFilters% .emptyInit zeroComparison% :=
      GradeStatementV11.certify (Raw.emptyInit $job) kernel_rfl%))
  auditGrade name.getId job.getId ``Raw.emptyInit
  let scope := Json.mkObj [("omitted", toJson [("expect", grade.position)]),
    ("constraints", toJson ks), ("pending", .arr #[])]
  let proof := Json.mkObj [("request", ← IO.FS.readFile "request"),
    ("statement", "GradeStatementV11.Claim"), ("slot", .null), ("grade", toJson grade)]
  IO.FS.writeFile "grade.json" (Json.mkObj [
    ("model", ← Report.model), ("statement", "EmptyInitStatementV11.Claim"),
    ("scope", scope), ("proof", proof)]).compress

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
  auditGrade name.getId job.getId ctor
  let slot : Option Nat := match ← observation with
    | .predicate i | .step i | .assumption i => some i
    | _ => none
  IO.FS.writeFile "grade.json" (Json.mkObj [
    ("request", ← IO.FS.readFile "request"), ("statement", "GradeStatementV11.Claim"),
    ("slot", toJson slot), ("grade", toJson grade)]).compress

end GradeRelease
