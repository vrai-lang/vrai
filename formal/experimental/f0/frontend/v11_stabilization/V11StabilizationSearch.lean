import V11StabilizationCert
import V11ResponseSearch

/-! Compute longest distances to leaves, ignoring self steps. Fail on
a changing cycle. Replay takes the numbers as untrusted candidates. -/
namespace F0.V11.Search
open Stabilization

private def distances (c : ConfinedContext) (vs : List V) : Option Rank := do
  let mut back : Std.TreeMap V (List V) V.cmp := ∅
  let mut count : Std.TreeMap V Nat V.cmp := ∅
  let mut work : Array (V × Nat) := #[]
  for v in vs do
    let ws := (onward c.context v).filter (!v.same ·)
    count := count.insert v ws.length
    for w in ws do back := back.insert w (v :: back.getD w [])
    if ws.isEmpty then work := work.push (v, 0)
  let mut i := 0
  let mut rank : Std.TreeMap V Nat V.cmp := ∅
  while h : i < work.size do
    let (v,n) := work[i]
    i := i + 1
    rank := rank.insert v n
    for w in back.getD v [] do
      let m := count.getD w 0
      if m == 1 then work := work.push (w,n+1)
      count := count.insert w (m-1)
  guard (rank.size == vs.length)
  return treeOf rank.toList

def proposeStability (path model : String) : IO Unit := do
  let g ← graphFile path
  let .ok c := readQ g model | IO.println "open: context"; return
  unless c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty do
    IO.println "open: other obligations"
    return
  let rules := c.standings.filterMap fun (k, _) => (Stabilization.read g model c k).map (k, ·)
  if rules.isEmpty then
    IO.println "open: property"
    return
  let .closed vs := explore c.context Select.replayable | IO.println "open: closure"; return
  IO.println s!"states {vs.length}"
  let some r := distances c vs | IO.println "open: changing cycle"; return
  unless vs.all (fun v => descends c r v (legal.steps c.base v)) do
    IO.println "open: continuation"
    return
  let ok := rules.filter fun (_, q) => vs.all (Stabilization.row c q)
  if ok.isEmpty then
    IO.println "open: local condition"
    return
  IO.FS.writeFile "cert.json" (Certificate.mk model none vs).toJson.compress
  IO.FS.writeFile "ranks.json" (r.toJson Lean.toJson).compress
  for (k, _) in ok do IO.println s!"candidate {occurrenceKey k}"

end F0.V11.Search
