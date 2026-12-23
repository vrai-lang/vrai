import BoundCheck
import CanonicalQuote

namespace Frontend.BoundFinite
open SourceSem Finite

-- Search and replay share only the literal encoding. No proposal module
-- is imported into the environment of the kernel replay.
deriving instance Lean.ToExpr for Val, Vals

-- Vals is mutually inductive with Val. Serialize children as JSON arrays.
private inductive Wire where
  | bool (b : Bool)
  | int (z : Int)
  | atom (domain : String) (index : Nat)
  | ctor (type : String) (index : Nat) (args : List Lean.Json)
  | set (elems : List Lean.Json)
  | map (keys vals : List Lean.Json)
  | seq (elems : List Lean.Json)
  | record (type : String) (names : List String) (vals : List Lean.Json)
  deriving Lean.ToJson, Lean.FromJson

private partial def encode (v : Val) : Lean.Json :=
  let children := fun (vs : Vals) => vs.toList.map encode
  Lean.toJson (α := Wire) (match v with
    | .bool b => .bool b
    | .int z => .int z
    | .atom d i => .atom d i
    | .ctor t i vs => .ctor t i (children vs)
    | .set vs => .set (children vs)
    | .map ks vs => .map (children ks) (children vs)
    | .seq vs => .seq (children vs)
    | .record t ns vs => .record t ns (children vs))

private partial def decode (j : Lean.Json) : Except String Val := do
  let children := fun (vs : List Lean.Json) => Vals.ofList <$> vs.mapM decode
  match ← Lean.fromJson? (α := Wire) j with
  | .bool b => return .bool b
  | .int z => return .int z
  | .atom d i => return .atom d i
  | .ctor t i vs => return .ctor t i (← children vs)
  | .set vs => return .set (← children vs)
  | .map ks vs => return .map (← children ks) (← children vs)
  | .seq vs => return .seq (← children vs)
  | .record t ns vs => return .record t ns (← children vs)

instance : Lean.ToJson Val := ⟨encode⟩
instance : Lean.FromJson Val := ⟨decode⟩
deriving instance Lean.ToExpr, Lean.ToJson, Lean.FromJson for Failure
deriving instance Lean.ToExpr, Lean.ToJson, Lean.FromJson for Witness

elab "readCandidate%" : term => do
  let data ← IO.FS.readFile "candidate.json"
  match Lean.Json.parse data >>= Lean.fromJson? (α := Witness) with
  | .ok w => return Lean.toExpr w
  | .error why => throwError "{why}"

end Frontend.BoundFinite
