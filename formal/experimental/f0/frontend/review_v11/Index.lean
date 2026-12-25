import Release

/-!
What the gate asks of a proof, printed for `index.py`. The lists are those that `Release.release` and
`Release.releaseAssumptions` use, so the index cannot say anything else. Nothing here proves or signs anything.
-/

open Lean Report

private def named (ns : List Name) : Json := toJson (ns.map toString)

/-- Every way to replay evidence. A route without a line here would be missing in the match of `Route.name` as well. -/
private def ways : List Route :=
  [.whole, .slots, .slotsC, .spans, .spansC, .edge, .map, .lasso, .clause, .orbit, .symbolic]

private def someone : F0.V11.Occurrence := ⟨0, 0⟩

#eval show IO Unit from do
  let statements := Statement.all.map fun s => (s.name, named (Release.roots s))
  let routes := ways.map fun r => (r.name, Json.mkObj [("safe", named (Release.needs false false false r)),
    ("safe, with steps", named (Release.needs true false false r)),
    ("safe, constrained", named (Release.needs false true false r)),
    ("failing", named (Release.needs false false true r)), ("requests hold", named (Release.mapNeeds r))])
  let outcomes : List (String × Json) := [
    ("properties hold", named (Release.judgedNeeds (.holds [someone]))),
    ("fair requests hold", named (Release.fairNeeds (.holds [] [someone]))),
    ("behavior: properties hold", named (Release.behaviorNeeds (.holds [someone] []))),
    ("behavior: fair requests hold", named (Release.behaviorNeeds (.holds [] [someone])))]
  let excluded : List (String × Json) := [("constants and namespaces", named Release.banned),
    ("modules", named Release.searches), ("lists of states under a symbolic proof", named Release.closures)]
  IO.FS.writeFile "index.facts.json" (Json.mkObj [("statements", .mkObj statements), ("routes", .mkObj routes),
    ("outcomes", .mkObj outcomes), ("excluded", .mkObj excluded)]).compress
