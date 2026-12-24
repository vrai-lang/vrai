import V11FairRefineCert
import V11TemporalQuote

/-!
# Quoting fair refinements and their certificates

As in `V11TemporalQuote`, this only writes literals. The kernel checks each context against `readF`, and each
certificate by the functions of `V11FairRefineCert`.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for Instance
deriving instance ToExpr for Expansion
deriving instance ToExpr for FairRefined
deriving instance ToExpr for Owed
deriving instance ToExpr for FairContext
deriving instance ToExpr for Station
deriving instance ToExpr for FairProof

def fairContextFile (path model : String) : TermElabM FairContext := do
  let _ ← refineContextFile path model .finite
  match readF (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "fair refinement: {e}"
  | .error _ => throwError "fair refinement: no meaning"

/-- What `readF` gives for a model of an exported graph. -/
elab "fair% " path:str model:str : term => do
  return toExpr (← fairContextFile path.getString model.getString)

/-! ## The file -/

def rowsJson (xs : List (List V)) : Json := .arr (xs.map fun vs => .arr (vs.map V.toJson).toArray).toArray

def valuesOf : Json → Except String (List V)
  | .arr vs => vs.toList.mapM V.ofJson
  | _ => throw "values"

def rowsOfJson : Json → Except String (List (List V))
  | .arr xs => xs.toList.mapM valuesOf
  | _ => throw "rows"

def Station.toJson (s : Station) : Json := .arr #[Lean.toJson s.nums, s.image.toJson,
  .arr (s.next.map V.toJson).toArray, rowsJson s.taken]

def Station.ofJson : Json → Except String Station
  | .arr #[nums, image, next, taken] => do
    pure ⟨← fromJson? nums, ← V.ofJson image, ← valuesOf next, ← rowsOfJson taken⟩
  | _ => throw "station"

def arcsJson (arcs : List Arc) : Json := .arr (arcs.map fun a => .arr #[.num a.src, .num a.dst, toJson a.marks]).toArray

def arcsOfJson : Json → Except String (List Arc)
  | .arr arcs => arcs.toList.mapM fun
    | .arr #[s, d, m] => do pure ⟨← fromJson? s, ← fromJson? d, ← fromJson? m⟩
    | _ => throw "arc"
  | _ => throw "arcs"

def FairProof.toJson (p : FairProof) : Json := .mkObj [
  ("ways", p.ways.toJson Way.toJson),
  ("stations", p.stations.toJson Station.toJson),
  ("images", p.images.toJson rowsJson),
  ("graphs", .arr (p.graphs.map fun (arcs, e) => .arr #[arcsJson arcs, e.toJson]).toArray)]

def FairProof.ofJson (j : Json) : Except String FairProof := do
  let .arr graphs ← j.getObjVal? "graphs" | throw "graphs"
  pure {
    ways := ← Map.ofJson Way.ofJson (← j.getObjVal? "ways")
    stations := ← Map.ofJson Station.ofJson (← j.getObjVal? "stations")
    images := ← Map.ofJson rowsOfJson (← j.getObjVal? "images")
    graphs := ← graphs.toList.mapM fun
      | .arr #[arcs, e] => do pure (← arcsOfJson arcs, ← Empty.ofJson e)
      | _ => throw "graph" }

/-- What the file has of one kind for the request `key`, written as `position.index`. -/
def requestEntry {α} (path key kind : String) (read : Json → Except String α) : IO α := do
  let j ← fileJson path
  match j.getObjVal? "requests" >>= (·.getObjVal? key) >>= (·.getObjVal? kind) >>= read with
  | .ok a => pure a
  | .error e => throw (.userError s!"{path}, request {key}, {kind}: {e}")

elab "fairLasso% " path:str key:str : term => do
  return toExpr (← requestEntry path.getString key.getString "lasso" Loop.ofJson)

elab "fairProof% " path:str key:str : term => do
  return toExpr (← requestEntry path.getString key.getString "proof" FairProof.ofJson)

/-- The trace of a start or a step that fails, last state first. -/
elab "fairTrace% " path:str : term => do
  match (← fileJson path.getString).getObjVal? "trace" >>= valuesOf with
  | .ok vs => return toExpr vs
  | .error e => throwError "{path.getString}: {e}"

end F0.V11
