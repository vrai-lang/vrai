import FairMap
import V11FairRefineSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.FairMap

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Evidence, ``Reason, ``keys, ``listings, ``outcome, ``temporal,
      ``binding, ``shape, ``labels, ``replay, ``Result, ``asked, ``replay_sound, ``check, ``check_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

/-! Untrusted, bounded proposal. One state search for the map and all
properties. Fair ways are independently replayed under each reading. -/

inductive Stop where
  | selection (reason : Reason)
  | states | limit | continuation | fairCycle | noProof | noProduct
  | rejected (reason : Reason)
  deriving DecidableEq, Repr

def propose (g : Surface.Graph) (m : String) : Except Stop Evidence := do
  let b ← (binding g m).mapError Stop.selection
  let .ok c := readF g m | throw (.selection .reader)
  let .ok (fair, answersT) := answers g m | throw (.selection .reader)
  let t := temporal c fair answersT
  if let some why := shape c t then throw (.selection why)
  let [f] := c.judged | throw (.selection .noFairRequest)
  let .closed vs := Search.exploreR c.whole 4096 | throw .states
  let tree := build vs
  if (limitsR c.program ⟨4096, 100000⟩ (.holds tree)).isSome then throw .limit
  let ways := Search.waysOf c.temporal vs
  let proof ← match Search.judgeF c vs ways f with
    | .holds p => pure p
    | .refuted i l =>
      if brokenF c b.slot i l then throw .fairCycle else throw .noProof
    | .unclosed => throw .continuation
    | _ => throw .noProof
  let mut ps := []
  for j in t.judged do
    let .holds p := Search.judge t vs ways j | throw .noProduct
    ps := (j.at_, p) :: ps
  return ⟨b, c.model.instances, f.goals.instances, tree, proof, ps.reverse⟩

def search (g : Surface.Graph) (m : String) : Except Stop (Σ e, Result g m e) := do
  let e ← propose g m
  let r ← (check g m e).mapError Stop.rejected
  return ⟨e, r⟩

def fixture (file : String) (dir := "graphs/") : IO Surface.Graph := do
  let json ← IO.FS.readFile (dir ++ file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file do throw (IO.userError s!"wrong export {file}")
  return g

def requireTest (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {label}")
  IO.println s!"PASS {label}"

def refuse (g : Surface.Graph) (m label : String) (e : Evidence) (why : Reason) : IO Unit := do
  match check g m e with
  | .error got => requireTest s!"{m} {label} expected={repr why} actual={repr got}" (decide (why = got))
  | .ok _ => throw (IO.userError s!"accepted {m} {label}")

def stop (g : Surface.Graph) (m : String) (why : Stop) : IO Unit := do
  match search g m with
  | .error got => requireTest s!"{m} search expected={repr why} actual={repr got}" (decide (why = got))
  | .ok _ => throw (IO.userError s!"accepted {m}")

def describe {g m e} (r : Result g m e) : String :=
  let b := e.binding
  s!"full states={e.states.count} map={b.mapPath} spec={b.specPath} at={occurrenceKey b.slot}" ++
    s!" source={e.source.map Search.instanceText} target={e.target.map Search.instanceText}" ++
    s!" properties={(asked r).map (occurrenceKey ·.1)} pending=[]"

-- cases.spock:61-73. Ordinary arrives holds, cycle has a fair 0,1
-- counterexample with the same map. Give the checker genuine ways,
-- stations, images and recomputed arcs, but claim the bad graph is empty.
def cycleControl (g : Surface.Graph) (good : Evidence) : IO Unit := do
  stop g "cycle" .fairCycle
  let .ok c := readF g "cycle" | throw (IO.userError "cycle reader")
  let [f] := c.judged | throw (IO.userError "cycle request")
  let .closed vs := Search.exploreR c.whole 4096 | throw (IO.userError "cycle tree")
  let .ok ways := Search.waysOf c.temporal vs | throw (IO.userError "cycle ways")
  let stations := treeOf (good.fair.stations.toList.map fun (v, s) =>
    (v, { s with taken := s.taken.take 1 }))
  let p := { good.fair with ways, stations }
  let some arcs := p.arcs c 0 false | throw (IO.userError "cycle arcs")
  requireTest "cycle reaches target graph" (!arcs.isEmpty && closes c.temporal good.states ways &&
    p.covers good.states && p.stations.toList.all (stationOk c f) && p.images.toList.all (imageOk f))
  refuse g "cycle" "false emptiness" { good with
    source := c.model.instances
    fair := { p with graphs := [(arcs, .done)] } } .fairProof

-- Existing ordinary comparison in v11/controls/fair_refine, cases.spock:
-- wrong_start (187) fails initially, wrong_step (182) on a mapped edge.
-- Empty binders (122,128) have no instance and must stay uncredited.
def controls : IO Unit := do
  let g ← fixture "cases.spock" ""
  let ⟨e, r⟩ ← IO.ofExcept ((search g "arrives").mapError reprStr)
  IO.println s!"PASS arrives {describe r}"
  cycleControl g e
  for (m, why) in [("wrong_start", Reason.mappedStart), ("wrong_step", Reason.mappedStep)] do
    let b ← IO.ofExcept ((binding g m).mapError reprStr)
    refuse g m "source map" { e with binding := b } why
  stop g "nothing_goal" (.selection .vacant)
  stop g "nothing_model" (.selection .vacant)
  stop g "several" (.selection .multiple)
  let ⟨a, ar⟩ ← IO.ofExcept ((search g "asked").mapError reprStr)
  IO.println s!"PASS asked {describe ar}"
  let [(k,p)] := a.properties | throw (IO.userError "expected one property")
  refuse g "asked" "shift property" { a with properties := [(⟨k.position, 1⟩,p)] } .properties
  refuse g "asked" "extra property" { a with properties := [(k,p),(k,p)] } .properties
  refuse g "asked" "bad temporal product" { a with properties := [(k,{ p with ways := .leaf })] } .product
  refuse g "asked" "missing continuation" { a with fair := { a.fair with ways := .leaf } } .fairProof

-- Only assertions and reporting use row numbers. Ordinary Spock: 213
-- par_reach:154-171 safe, 393 states, and 220 pcr_product:196-214 safe,
-- 305 states, including primer_depleted. 221 pcr_clean:95-98 has no fair target.
def targets (id : Nat) (g : Surface.Graph) (m : String) (e : Evidence) : IO Unit := do
  let b := e.binding
  requireTest s!"{id} binding" (decide (b.slot = ⟨11,0⟩) &&
    b.mapPath == ["State", if id == 213 then "as_reachable" else "as_stages"])
  let weak := fun pos i => Instance.mk ⟨pos, i⟩ false [] []
  if id == 213 then
    let proc := fun i => Instance.mk ⟨10,0⟩ false ["p"] [.con i []]
    requireTest "213 complete" (e.states.count == 393 && decide (e.source = [proc 0, proc 1]) &&
      decide (e.target = [weak 2 0]) && e.properties.isEmpty)
    refuse g m "changed map" { e with binding := { b with mapPath := ["State", "other"] } } .binding
    refuse g m "drop bound process" { e with source := e.source.drop 1 } .source
    refuse g m "exchange bound processes" { e with source := e.source.reverse } .source
  else
    requireTest "220 complete" (e.states.count == 305 && decide (e.source = (List.range 4).map (weak 10)) &&
      decide (e.target = (List.range 4).map (weak 2)) && decide (keys e = [⟨9,0⟩]))
    refuse g m "drop target" { e with target := e.target.drop 1 } .target
    refuse g m "drop clause graph" { e with fair := { e.fair with graphs := e.fair.graphs.drop 1 } } .clauses
    refuse g m "drop property" { e with properties := [] } .properties
    let plain ← fixture "specs/pcr_stages.spock"
    refuse plain "five" "plain target" e .noFairRequest

def corpus : IO Unit := do
  let requests ← IO.FS.lines "requests.tsv"
  unless requests.size == 294 do throw (IO.userError "incomplete corpus")
  let numbered := requests.toList.zipIdx
  let first := fun (x : String × Nat) => [213,220].contains (x.2 + 1)
  for (line, i) in (numbered.filter first ++ numbered.filter (!first ·)) do
    let [file, model] := line.splitOn "\t" | throw (IO.userError "bad request")
    let g ← fixture file
    let id := i + 1
    let start ← IO.monoMsNow
    let result := search g model
    let elapsed := (← IO.monoMsNow) - start
    let tag := s!"ROW {id} {file} {model} {elapsed}ms"
    match result with
    | .error why =>
      IO.println s!"{tag} refused {repr why}"
      if first (line, i) then throw (IO.userError s!"missing full answer {id}")
      if id == 221 then requireTest "221 plain refusal" (decide (why = .selection .noFairRequest))
    | .ok ⟨e, r⟩ =>
      IO.println s!"{tag} {describe r}"
      if id == 221 then throw (IO.userError "accepted plain refinement")
      if first (line, i) then targets id g model e
    (← IO.getStdout).flush

end F0.V11.Compiled.FairMap

open F0.V11.Compiled.FairMap in
def main : IO Unit := do
  controls
  corpus
