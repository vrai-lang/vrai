import BoundData

namespace Frontend.BoundFinite
open SourceSem F0.Canonical

def describe : Gap → String
  | .frame s => "frame " ++ s
  | .name s => "name " ++ s
  | .construct s span => s!"{s} at {span.lo}..{span.hi}"
  | .fuel => "fuel"

def input : IO Surface.Graph := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "graph.json") >>= Surface.decodeGraph)

-- Untrusted BFS. Stop on the first gap, never pass one off as a violation.
def bfs (c : Context) (limit : Nat) : Nat → List Val → List (List Val) →
    Except String (List Val × Option Failure)
  | _,seen,[] => return (seen,none)
  | 0,_,_ => throw "limit: traversal"
  | _+1,_,[]::_ => throw "empty path"
  | n+1,seen,(v::path)::q => do
    match c.diagnostic v with
    | .gap .fuel => throw "limit: evaluator fuel"
    | .gap g => throw ("unsupported: " ++ describe g)
    | .fault => throw "diagnostic drift"
    | .ok (some f) => return (v::path,some f)
    | .ok none =>
      let new := (c.edges v).filter (fun y => !decide (y ∈ seen))
      if seen.length + new.length > limit then throw "limit: state count"
      bfs c limit n (seen ++ new) (q ++ new.map (· :: v :: path))

def propose (g : Surface.Graph) (m : String) (fuel : Nat) : Except String Finite.Witness := do
  let c ← match read g m with
    | .error (.gap (.frame "match admission")) => throw "canonical match refusal"
    | .error _ => throw "unexpected canonical refusal"
    | .ok c => pure c
  if c.starts.length > fuel then throw "limit: starts"
  let omitted := Expanded.omitted c.plan
  let (vs,f) ← bfs c fuel fuel c.starts (c.starts.map ([·]))
  return ⟨policy,omitted,vs,f⟩

elab "boundCandidate% " model:str fuel:num : term => do
  match propose (← input) model.getString fuel.getNat with
  | .error reason => throwError "search refused: {reason}"
  | .ok w =>
    IO.FS.writeFile "candidate.json" (Lean.toJson w).compress
    return Lean.toExpr w

end Frontend.BoundFinite
