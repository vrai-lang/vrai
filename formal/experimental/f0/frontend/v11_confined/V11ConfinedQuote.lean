import V11ConfinedCert
import V11BehaviorQuote

/-!
# Quoting properties within constraints and their certificates

As in `V11TemporalQuote`, this only writes literals. The kernel checks each context against `readQ`, and each certificate by the
functions of `V11ConfinedCert`. A certificate file has, for each judged property, what proves it, a trace or a lasso.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for AtomQ
deriving instance ToExpr for Duty
deriving instance ToExpr for Matter
deriving instance ToExpr for JudgedQ
deriving instance ToExpr for AskedQ
deriving instance ToExpr for ConfinedContext
deriving instance ToExpr for Dead
deriving instance ToExpr for KeptQ

/-- What `readQ` gives for a model of an exported graph. -/
elab "confined% " path:str model:str : term => do
  match readQ (← graphFile path.getString) model.getString with
  | .ok c => return toExpr c
  | .error (.admission e) => throwError "properties: {e}"
  | .error _ => throwError "properties: no meaning"

/-! ## The file -/

def Dead.toJson (d : Dead) : Json := .mkObj [
  ("nodes", d.nodes.toJson fun rows => Lean.toJson rows),
  ("arcs", .arr (d.arcs.map fun a => .arr #[.num a.src, .num a.dst, Lean.toJson a.marks]).toArray),
  ("empty", d.empty.toJson), ("grouped", Lean.toJson d.grouped)]

def Dead.ofJson (j : Json) : Except String Dead := do
  let .arr arcs ← j.getObjVal? "arcs" | throw "arcs"
  pure {
    nodes := ← Map.ofJson fromJson? (← j.getObjVal? "nodes")
    arcs := ← arcs.toList.mapM fun
      | .arr #[s, d, m] => do pure ⟨← fromJson? s, ← fromJson? d, ← fromJson? m⟩
      | _ => throw "arc"
    empty := ← Empty.ofJson (← j.getObjVal? "empty")
    grouped := ← fromJson? ((j.getObjVal? "grouped").toOption.getD (.bool false)) }

def KeptQ.toJson (p : KeptQ) : Json := .mkObj [
  ("ways", p.ways.toJson Way.toJson), ("dead", .arr (p.dead.map Dead.toJson).toArray)]

def KeptQ.ofJson (j : Json) : Except String KeptQ := do
  let .arr ds ← j.getObjVal? "dead" | throw "dead"
  pure ⟨← Map.ofJson Way.ofJson (← j.getObjVal? "ways"), ← ds.toList.mapM Dead.ofJson⟩

def traceJson (tr : List V) : Json := .arr (tr.map V.toJson).toArray

def traceOfJson : Json → Except String (List V)
  | .arr vs => vs.toList.mapM V.ofJson
  | _ => throw "trace"

elab "within% " path:str key:str : term => do return toExpr (← entry path.getString key.getString "kept" KeptQ.ofJson)
elab "exit% " path:str key:str : term => do return toExpr (← entry path.getString key.getString "trace" traceOfJson)
elab "around% " path:str key:str : term => do return toExpr (← entry path.getString key.getString "lasso" Loop.ofJson)

/-- Why no fair behavior goes on from a state within the constraints: a trace to it, last state first, and the proof. -/
def stuckQ (path : String) : IO (List V × Dead) := do
  let j ← fileJson path
  let read := do
    let s ← j.getObjVal? "stuck"
    pure (← traceOfJson (← s.getObjVal? "trace"), ← Dead.ofJson (← s.getObjVal? "dead"))
  match read with
  | .ok a => pure a
  | .error e => throw (.userError s!"{path}, stuck: {e}")

elab "stuckTrace% " path:str : term => do return toExpr (← stuckQ path.getString).1
elab "stuckDead% " path:str : term => do return toExpr (← stuckQ path.getString).2

end F0.V11
