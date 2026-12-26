import Release

/-!
What the gate asks of a proof, printed for `index.py`. The lists are those that `Release.release` and
`Release.releaseAssumptions` use, so the index cannot say anything else. Nothing here proves or signs anything.
-/

open Lean Report

private def named (ns : List Name) : Json := toJson (ns.map toString)

/-- Every way to replay evidence. A route without a line here would be missing in the match of `Route.name` as well. -/
private def ways : List Route :=
  [.whole, .slots, .slotsC, .spans, .spansC, .edge, .map, .lasso, .miss, .exit, .round, .clause, .orbit, .symbolic]

/-- Every choice of some of these. -/
private def choices : List Part → List (List Part)
  | [] => [[]]
  | p :: ps => (choices ps).flatMap fun some' => [some', p :: some']

private def someone : F0.V11.Occurrence := ⟨0, 0⟩

#eval show IO Unit from do
  -- The parts of a result decide its statement: no choice of them fits two statements about states.
  for parts in choices Part.all do
    let fitting := Statement.all.filter fun s => s != .assumptions && s.shape.fits parts
    if fitting.length > 1 then
      throw (IO.userError s!"{fitting.map (·.name)} have {parts.map (·.name)} in common")
  let shapes := Statement.all.map fun s => (s.name, Json.mkObj
    [("needs", toJson (s.shape.needs.map (·.map (·.name)))), ("may", toJson (s.shape.may.map (·.name)))])
  let statements := Statement.all.map fun s => (s.name, named (Release.roots s))
  let routes := ways.map fun r => (r.name, Json.mkObj [("safe", named (Release.needs false false false r)),
    ("safe, with steps", named (Release.needs true false false r)),
    ("safe, constrained", named (Release.needs false true false r)),
    ("failing", named (Release.needs false false true r)), ("requests hold", named (Release.mapNeeds r))])
  let outcomes : List (String × Json) := [
    ("progress with steps", named ProgressAudit.steps),
    ("properties hold", named (Release.judgedNeeds (.holds [someone]))),
    ("the past or a deadline holds by replay", named (Release.recallingNeeds (.holds [] [someone]))),
    ("all past properties hold by induction", named Release.historyNeeds),
    ("an older property holds beside one", named (Release.recallingNeeds (.holds [someone] [someone]))),
    ("a property of branching time holds", named (Release.forkingNeeds (.holds [] [] [someone]))),
    ("older properties hold beside one", named (Release.forkingNeeds (.holds [someone] [someone] [someone]))),
    ("a property of branching time fails", named (Release.forkingNeeds (.refuted someone (.path [])))),
    ("a property about chances holds", named (Release.chancingNeeds (.holds [someone]))),
    ("a property about chances fails", named (Release.chancingNeeds (.refuted someone (.bool true)))),
    ("a property holds within constraints", named (Release.confiningNeeds (.holds [someone]))),
    ("fair requests hold", named (Release.fairNeeds (.holds [] [someone]))),
    ("behavior: properties hold", named (Release.behaviorNeeds (.holds [someone] []))),
    ("behavior: fair requests hold", named (Release.behaviorNeeds (.holds [] [someone])))]
  let excluded : List (String × Json) := [("constants and namespaces", named Release.banned),
    ("modules", named Release.searches), ("lists of states under a symbolic proof", named Release.closures)]
  IO.FS.writeFile "index.facts.json" (Json.mkObj [("statements", .mkObj statements), ("parts", .mkObj shapes),
    ("routes", .mkObj routes),
    ("outcomes", .mkObj outcomes), ("excluded", .mkObj excluded)]).compress
