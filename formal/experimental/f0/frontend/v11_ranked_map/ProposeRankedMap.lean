import SpecRank
import RankedMapCert
import RankHint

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

def proposeRankedMap (args : List String) : IO UInt32 := do
  let (adjust, args) := match args with
    | "declared" :: rest => (declaredIntervals, rest)
    | _ => (id, args)
  let (spec, args) := match args with
    | "spec" :: rest => (true, rest)
    | _ => (false, args)
  if let "rank" :: rest := args then
    if spec then
      return ← rankWith rest adjust fun g m k => do
        let some d := SpecRank.read g m | throw (.admission "spec ranking")
        unless k == d.index do throw (.admission "spec index")
        -- Only writer metadata. The kernel reads the optional property independently.
        return (⟨d.fairness, d.witness.source.helper, 0, [], d.position, [d.entry]⟩, d.witness)
    return ← rankWith rest adjust
  let graph :: model :: _ := args | throw (.userError "expected a graph and a model")
  let g ← graphFile graph
  -- The symbolic writer checks init itself. Only the request tables are
  -- needed here, even when the model has many possible starts.
  let some (_, _, maps, goals) := WithinRank.readRows g model | throw (.userError "no fair reading")
  let (k, r) ← if spec then do
    let some d := SpecRank.read g model | throw (.userError "no matching spec ranking")
    pure (d.index, d.witness)
  else do
    let .ok (p, _) := prepare g model | throw (.userError "no plan")
    let .ok rs := rankingsOf p model | throw (.userError "no rankings")
    let some k := (List.range rs.entries.length).find? (fun i => (rankSource p model rs i).isOk)
      | throw (.userError "no leads-to ranking")
    let .ok (_, r) := rankedOf g model k | throw (.userError "ranking does not load")
    pure (k, r)
  writeWith id (fun _ _ _ j => do
    let j := { j with h := { j.h with steps := r.table }, phase := "fairness" }
    let ts ← goals.mapM fun f => (connecting r f (source j.c j.h)).run j
    return [("links", enc ts), ("index", enc k)]) args (fun _ _ _ => pure maps) adjust

end F0.V11.Sym.Make
