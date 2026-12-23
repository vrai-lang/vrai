import ExpandedCheck
import FiniteSearch

namespace Frontend.Expanded
open SourceSem

-- Untrusted BFS. Stop on the first gap, never pass one off as a violation.
def search (c : Ctx) (limit : Nat) : Nat → List Val → List (List Val) →
    Except String (List Val × Option Failure)
  | _,seen,[] => return (seen,none)
  | 0,_,_ => throw "limit: traversal"
  | _+1,_,[]::_ => throw "empty path"
  | n+1,seen,(v::path)::q => do
    match ExpandedSystem.diagnose c v with
    | .gap .fuel => throw "limit: evaluator fuel"
    | .gap g => throw ("unsupported: " ++ Finite.describe g)
    | .fault => throw "diagnostic drift"
    | .ok (some f) => return (v::path,some f)
    | .ok none =>
      let new := (successors c v).filter (fun y => !decide (y ∈ seen))
      if seen.length + new.length > limit then throw "limit: state count"
      search c limit n (seen ++ new) (q ++ new.map (· :: v :: path))

def propose (g : Surface.Graph) (m : String) (fuel : Nat) : Except String Finite.Witness := do
  let s ← select g m
  if s.starts.length > fuel then throw "limit: starts"
  let (vs,f) ← search s.ctx fuel fuel s.starts (s.starts.map ([·]))
  return ⟨policy,omitted s.plan,vs,f⟩

elab "expandedCandidate% " model:str fuel:num : term => do
  match propose (← Finite.input) model.getString fuel.getNat with
  | .error reason => throwError "search refused: {reason}"
  | .ok w =>
    IO.FS.writeFile "candidate.json" (Lean.toJson w).compress
    return Lean.toExpr w

end Frontend.Expanded
