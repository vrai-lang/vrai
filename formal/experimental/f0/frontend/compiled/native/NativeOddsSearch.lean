import OddsMany
import BoundedReach
import CheckBytes
import NativeSearch

/-! Untrusted proposals only. Explore once, retain the scheduler's partition
of the charged edges, and rank each source occurrence on that same graph.
Only NativeOdds.certify can turn the complete list into a checked report. -/
namespace F0.V11.Compiled.NativeOdds

-- Each nonempty arm gets its own index. Two outcomes of one arm may
-- coincide, and two different arms may have exactly the same support.
private structure Network where
  incoming : Array (List (Nat × Nat))
  counts : Array Nat
  arms : Nat

/-- BoundedReach supplies the raw outcomes in action order. Re-read the
arm boundaries from the program, consuming exactly that row, duplicates
included. No edge or arm from a different exploration can enter the index. -/
private def network (p : Program) (vs : List V) (rows : List (List V)) :
    Except Reason Network := do
  let ids : Std.TreeMap V Nat V.cmp := vs.zipIdx.foldl (fun m (v, i) => m.insert v i) ∅
  unless vs.length == ids.size && rows.length == ids.size do
    throw (.invalid "probability states")
  let mut incoming : Array (List (Nat × Nat)) := Array.replicate ids.size []
  let mut counts : Array Nat := #[]
  let mut arms := 0
  for v in vs, row in rows do
    let choices := p.choices v
    let mut rest := row
    for outcomes in choices do
      if outcomes.isEmpty then throw (.invalid "empty probability arm")
      let arc := (counts.size, arms)
      for w in outcomes do
        let x :: xs := rest | throw (.invalid "extra probability outcome")
        unless x.same w do throw (.invalid "probability outcome order")
        rest := xs
        let some k := ids.get? w | throw (.invalid "probability closure")
        incoming := incoming.modify k (arc :: ·)
      arms := arms + 1
    unless rest.isEmpty do throw (.invalid "missing probability outcome")
    counts := counts.push choices.length
  return ⟨incoming, counts, arms⟩

private abbrev Ranks := Array (Option Nat)

/-- As in OddsFeed, targets have rank zero. A frontier contains only
newly ranked states, so each incoming edge is visited at most once.
Draws require one hit per arm. Leads require any hit, avoiding the goal
on the way to a losing region in the almost-sure case. -/
private def ranks (net : Network) (everyArm : Bool) (targets : Array Bool)
    (avoid : Option (Array Bool) := none) : Except Reason Ranks := do
  let n := net.incoming.size
  unless targets.size == n do throw (.invalid "probability targets")
  let mut known : Ranks := Array.replicate n none
  let mut wave : List Nat := []
  for target in targets, i in [:n] do
    if target then
      known := known.setIfInBounds i (some 0)
      wave := i :: wave
  let mut need := net.counts
  let mut hit := Array.replicate net.arms false
  for depth in [:n] do
    if wave.isEmpty then break
    let mut next : List Nat := []
    for i in wave do
      let some incoming := net.incoming[i]? | throw (.invalid "probability frontier")
      for (src, arm) in incoming do
        let some old := known[src]? | throw (.invalid "probability predecessor")
        if old.isSome then continue
        if let some blocked := avoid then
          let some stop := blocked[src]? | throw (.invalid "probability goal")
          if stop then continue
        if everyArm then
          let some paid := hit[arm]? | throw (.invalid "probability arm")
          if paid then continue
          hit := hit.setIfInBounds arm true
          let some left := need[src]? | throw (.invalid "probability arm count")
          need := need.setIfInBounds src (left - 1)
          if left != 1 then continue
        known := known.setIfInBounds src (some (depth + 1))
        next := src :: next
    wave := next
  unless wave.isEmpty do throw (.exhausted "probability ranks")
  return known

-- The state vector is in V.cmp order. Dropping unranked entries keeps
-- that order for the balanced map used by the certificate checker.
private def emitRanks (vs : List V) (r : Ranks) : Except Reason (Map Nat) := do
  unless vs.length == r.size do throw (.invalid "probability rank count")
  let entries := (vs.zip r.toList).filterMap fun (v, k) => k.map (v, ·)
  let some t := NativeSearch.treeOf entries | throw (.exhausted "probability rank tree")
  return t

private def oddsFor (net : Network) (vs : List V) (j : JudgedD) : Except Reason Odds := do
  let mut goals : Array Bool := #[]
  for v in vs do
    match j.truth v with
    | .ok b => goals := goals.push b
    | .gap .fuel => throw (.exhausted "probability goal evaluation")
    | .gap _ => throw (.unsupported "probability goal gap")
    | .fault => throw (.unsupported "probability goal fault")
  match j.ask with
  | .positivelyExists =>
    let leads ← ranks net false goals
    return ⟨.leaf, ← emitRanks vs leads⟩
  | .positivelyAll =>
    let draws ← ranks net true goals
    return ⟨← emitRanks vs draws, .leaf⟩
  | .almostSurely =>
    let draws ← ranks net true goals
    let leads ← ranks net false (draws.map Option.isNone) (some goals)
    return ⟨← emitRanks vs draws, ← emitRanks vs leads⟩

private def reachError : ReachStop → Reason
  | .starts | .states => .exhausted "probability states"
  | .steps => .exhausted "probability steps"
  | .bytes => .exhausted "probability graph bytes"
  | .fuel | .depth | .fanout => .exhausted "probability exploration"
  | _ => .unsupported "no bounded closed graph"

def propose (c : ProbContext) (l : Limits) : Except Reason (Tree × List OddsMany.Evidence) := do
  let count := c.judged.length
  if count == 0 || c.base.starts.isEmpty then throw (.unsupported "empty probability request")
  -- One slice for the cover and raw rows. Per occurrence reserve four
  -- slices for two subsets of the state keys, a start and label, and
  -- rank/tag overhead. No per-question reset of the request budget.
  let slice := l.budget / (1 + 4 * count)
  let lim : ReachLimits := ⟨l.maxStates, 10000, l.maxStates, l.maxSteps, slice, 10000000⟩
  let .closed t vs rows ← (BoundedReach.explore c.older.older.older.refined lim).mapError reachError
    | throw (.unsupported "no bounded closed graph")
  if slice < 64 + 8 * vs.length then throw (.exhausted "rank budget")
  let net ← network c.base vs rows
  let mut es : List OddsMany.Evidence := []
  for j in c.judged do
    let odds ← oddsFor net vs j
    let loss := c.base.starts.find? (!odds.value · j.ask)
    es := OddsMany.Evidence.mk (OddsMany.label j) odds loss :: es
  return (t, es.reverse)

end F0.V11.Compiled.NativeOdds
