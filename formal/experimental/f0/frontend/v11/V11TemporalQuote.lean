import V11TemporalCert
import V11RefineQuote

/-!
# Quoting temporal properties and their certificates

As in `V11RefineQuote`, this only writes literals. The kernel checks each context against `readT`, and each
certificate by the functions of `V11TemporalCert`. A certificate file has, beside the closed set of states, a path
to each of them, and for each judged property a lasso or a proof.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Form
deriving instance ToExpr for Part
deriving instance ToExpr for Clause
deriving instance ToExpr for Fairness
deriving instance ToExpr for JudgedT
deriving instance ToExpr for AskedT
deriving instance ToExpr for TemporalContext
deriving instance ToExpr for Ending
deriving instance ToExpr for Loop
deriving instance ToExpr for Way
deriving instance ToExpr for Map
deriving instance ToExpr for Arc
deriving instance ToExpr for Empty
deriving instance ToExpr for Proof

def temporalContextFile (path model : String) : TermElabM TemporalContext := do
  let _ ← refineContextFile path model .finite
  match readT (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "properties: {e}"
  | .error _ => throwError "properties: no meaning"

/-- What `readT` gives for a model of an exported graph. -/
elab "temporal% " path:str model:str : term => do
  return toExpr (← temporalContextFile path.getString model.getString)

partial def treeOf {α} : List (V × α) → Map α
  | [] => .leaf
  | xs =>
    let n := xs.length / 2
    match xs.drop n with
    | (v, a) :: rest => .node (treeOf (xs.take n)) v a (treeOf rest)
    | [] => .leaf

/-! ## The file -/

def Loop.toJson (l : Loop V) : Json := .mkObj [("states", .arr (l.states.map V.toJson).toArray),
  ("back", match l.ending with | .stutters => .null | .back to => .num to)]

/-- A lasso is written as the trace of the engine: the states in order, and the place that the last one steps
back to, counted from 0, or none if it stutters. -/
def Loop.ofJson (j : Json) : Except String (Loop V) := do
  let .arr vs ← j.getObjVal? "states" | throw "lasso states"
  let e ← match ← j.getObjVal? "back" with
    | .null => pure Ending.stutters
    | .num ⟨.ofNat to, 0⟩ => pure (.back to)
    | _ => throw "lasso ending"
  match Loop.of (← vs.toList.mapM V.ofJson) e with
  | some l => pure l
  | none => throw "the lasso goes back to no state"

def Way.toJson : Way → Json
  | .loop l => l.toJson
  | .step n v => .arr #[.num n, v.toJson]

def Way.ofJson : Json → Except String Way
  | .arr #[n, v] => do pure (.step (← fromJson? n) (← V.ofJson v))
  | j => do pure (.loop (← Loop.ofJson j))

def Map.toJson {α} (f : α → Json) (t : Map α) : Json := .arr (t.toList.map fun (v, a) => .arr #[v.toJson, f a]).toArray

def Map.ofJson {α} (f : Json → Except String α) : Json → Except String (Map α)
  | .arr xs => do
    let all ← xs.toList.mapM fun
      | .arr #[v, a] => do pure (← V.ofJson v, ← f a)
      | _ => throw "map entry"
    pure (treeOf all)
  | _ => throw "map"

partial def Empty.toJson : Empty → Json
  | .done => .arr #["done"]
  | .often c => .arr #["often", .num c]
  | .strong i t rest => .arr #["strong", .num i, .num t, rest.toJson]
  | .split n l h => .arr #["split", .num n, l.toJson, h.toJson]

partial def Empty.ofJson : Json → Except String Empty
  | .arr #[.str "done"] => .ok .done
  | .arr #[.str "often", c] => do pure (.often (← fromJson? c))
  | .arr #[.str "strong", i, t, rest] => do pure (.strong (← fromJson? i) (← fromJson? t) (← ofJson rest))
  | .arr #[.str "split", n, l, h] => do pure (.split (← fromJson? n) (← ofJson l) (← ofJson h))
  | _ => .error "emptiness"

def Proof.toJson (p : Proof) : Json := .mkObj [
  ("ways", p.ways.toJson Way.toJson),
  ("nodes", p.nodes.toJson fun rows => Lean.toJson rows),
  ("arcs", .arr (p.arcs.map fun a => .arr #[.num a.src, .num a.dst, Lean.toJson a.marks]).toArray),
  ("empty", p.empty.toJson)]

def Proof.ofJson (j : Json) : Except String Proof := do
  let .arr arcs ← j.getObjVal? "arcs" | throw "arcs"
  pure {
    ways := ← Map.ofJson Way.ofJson (← j.getObjVal? "ways")
    nodes := ← Map.ofJson fromJson? (← j.getObjVal? "nodes")
    arcs := ← arcs.toList.mapM fun
      | .arr #[s, d, m] => do pure ⟨← fromJson? s, ← fromJson? d, ← fromJson? m⟩
      | _ => throw "arc"
    empty := ← Empty.ofJson (← j.getObjVal? "empty") }

def fileJson (path : String) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (.userError s!"{path}: {e}")

def occurrenceKey (k : Occurrence) : String := s!"{k.position}.{k.index}"

/-- What the file has of one kind for the property `key`, written as `position.index`. -/
def entryOf {α} (j : Json) (path key kind : String) (read : Json → Except String α) : IO α := do
  match j.getObjVal? "properties" >>= (·.getObjVal? key) >>= (·.getObjVal? kind) >>= read with
  | .ok a => pure a
  | .error e => throw (.userError s!"{path}, property {key}, {kind}: {e}")

def entry {α} (path key kind : String) (read : Json → Except String α) : IO α := do
  entryOf (← fileJson path) path key kind read

elab "lasso% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "lasso" Loop.ofJson)

elab "proof% " path:str key:str : term => do
  return toExpr (← entry path.getString key.getString "proof" Proof.ofJson)

/-- Why no fair behavior goes on from a reachable state: the state, and a proof without ways. -/
def stuckFile (path : String) : IO (V × Proof) := do
  let j ← fileJson path
  let read := do
    let s ← j.getObjVal? "stuck"
    pure (← V.ofJson (← s.getObjVal? "state"), ← Proof.ofJson (← s.getObjVal? "proof"))
  match read with
  | .ok a => pure a
  | .error e => throw (.userError s!"{path}, stuck: {e}")

elab "stuckState% " path:str : term => do return toExpr (← stuckFile path.getString).1
elab "stuckProof% " path:str : term => do return toExpr (← stuckFile path.getString).2

/-- Each state with the one that it was found from, the last found first. -/
elab "paths% " path:str : term => do
  let j ← fileJson path.getString
  let read : Except String (List (V × Option V)) := do
    let .arr xs ← j.getObjVal? "paths" | throw "paths"
    xs.toList.mapM fun
      | Json.arr #[v, .null] => do pure (← V.ofJson v, none)
      | .arr #[v, .arr #[w]] => do pure (← V.ofJson v, some (← V.ofJson w))
      | _ => throw "path"
  match read with
  | .ok xs => return toExpr xs
  | .error e => throwError "{path.getString}: {e}"

end F0.V11
