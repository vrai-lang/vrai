import RankedMapCert
import RankHint
import DeclaredIntervals

/-! Untrusted. Make a case tree for each fair request on the same invariant as
the map and the ranking. The first readable ranking is the CLI's choice. -/
namespace F0.V11.Sym.Make
open Lean Surface SourceSem

partial def connecting (r : Ranked) (f : FairRefined) (x : Ctx) : Make (Case Unit) := do
  let s := (← job).h.shape
  let more := fun ws => onward "weak fairness does not follow from the property" x ws (connecting r f)
  match sev f.refined.table x.cube budget [s] (.call f.refined.map [.var 0]) with
  | .ok a =>
    let results := f.goals.fairness.clauses.map (RankedMap.goal r f.goals.fairness x.cube s a)
    if results.all isTrue then return .leaf ()
    more (results.flatMap needs)
  | e => more (needs e)

def firstRanking (p : Loading.Plan) (model : String) : Except String Nat := do
  let .ok rs := rankingsOf p model | throw "no rankings"
  let some k := (List.range rs.entries.length).find? (fun i => (rankSource p model rs i).isOk)
    | throw "no leads-to ranking"
  return k

def proposeRankedMap (args : List String) : IO UInt32 := do
  let (adjust, args) := match args with
    | "declared" :: rest => (declaredIntervals, rest)
    | _ => (id, args)
  if let "rank" :: rest := args then return ← rankWith rest adjust
  let graph :: model :: _ := args | throw (.userError "expected a graph and a model")
  let g ← graphFile graph
  let some a := RankedMap.candidate g model | throw (.userError "no fair reading")
  let .ok (p, _) := prepare g model | throw (.userError "no plan")
  let k ← IO.ofExcept (firstRanking p model)
  let .ok (_, r) := rankedOf g model k | throw (.userError "ranking does not load")
  writeWith args adjust (fun _ _ _ => pure a.all) fun j => do
    let j := { j with h := { j.h with steps := r.table }, phase := "fairness" }
    let ts ← a.judged.mapM fun f => (connecting r f (source j.c j.h)).run j
    return [("links", enc ts), ("index", enc k)]

end F0.V11.Sym.Make
