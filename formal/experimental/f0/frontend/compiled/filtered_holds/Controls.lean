import FilteredHolds
import V11ConfinedSearch
import V11FairRefineSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.FilteredHolds

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Label, ``Products, ``Evidence, ``Reason, ``Decision, ``keys,
      ``slots, ``shape, ``fits, ``spendMap, ``spendSplit, ``small,
      ``asked, ``established, ``Sound, ``Result, ``decision, ``replay,
      ``all_sound, ``conditional, ``verify, ``check, ``check_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

/-! The proposer has no role in the proof. Build a single admitted
state graph. Linear.spaceOf computes enabledness on raw actions before
looking up their destinations. Only admitted pairs can take an action.
For an outer always, start the negated body at every admitted state. -/

inductive Stop where
  | selection (reason : Reason)
  | states | limit | continuation | noProduct
  | rejected (reason : Reason)
  deriving DecidableEq, Repr

structure Frame where
  c : ConfinedContext
  space : Search.Linear.Space
  base : Evidence

def frame (g : Surface.Graph) (m : String) : Except Stop Frame := do
  let .ok (_, fs) := prepare g m | throw (.selection .reader)
  if fs.isEmpty then throw (.selection .plain)
  let .ok c := readQ g m | throw (.selection .reader)
  if let some why := shape c then throw (.selection why)
  if c.judged.isEmpty then
    let [(k, _)] := c.standings | throw (.selection .unsupported)
    unless (Recurrence.readRule g m c k).isSome do throw (.selection .unsupported)
    unless RecurrenceStatementV11.describe g m k == some ([], fs.map (·.setting), [k]) do
      throw (.selection .scope)
  let .closed vs := Search.exploreR c.refined 8192 | throw .states
  let tree := build vs
  unless fits c tree do throw .limit
  let some space := Search.Linear.spaceOf c.strict vs (onward c.context) | throw .continuation
  let some ways := Search.Linear.waysOf c.strict space | throw .continuation
  let base := Evidence.mk (fs.map fun f => (f.setting, f.name)) c.model.expansion.instances tree ways
    (c.standings.map fun a => (a.1, []))
  return ⟨c, space, base⟩

def propose (f : Frame) : Except Stop Evidence := do
  if f.c.judged.isEmpty then return f.base
  let mut products := []
  for j in f.c.judged do
    let mut parts := []
    for duty in j.duties do
      if let .live p := duty then
        let (body, seeds) := match p.plain with
          | .always inner => (inner, f.space.states.toList)
          | whole => (whole, f.c.base.starts.filter (admitted f.c.context none))
        let some proof := Search.Linear.judge f.c.strict f.space f.base.ways (j.about p) body seeds
          | throw .noProduct
        parts := Dead.mk proof.nodes proof.arcs proof.empty false :: parts
    products := (j.at_, parts.reverse) :: products
  return { f.base with properties := products.reverse }

def searchFrom (g : Surface.Graph) (m : String) (f : Frame) : Except Stop (Σ e, Result g m e) := do
  let e ← propose f
  let r ← (check g m e).mapError Stop.rejected
  return ⟨e, r⟩

def search (g : Surface.Graph) (m : String) : Except Stop (Σ e, Result g m e) := do
  searchFrom g m (← frame g m)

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
  let result := match decision r with
    | .temporal => "holds"
    | .conditional k p =>
      let status := match p with
        | .impossible => "impossible"
        | .witnessed => "witnessed"
        | .unknown => "unknown"
      s!"conditional_recurrence at={occurrenceKey k} premise={status}"
  s!"full_constrained {result} filters={e.filters} omissions=[] pending=[] states={e.states.count}" ++
    s!" properties={(keys e).map occurrenceKey} fairness={e.fairness.map Search.instanceText}"

def positive (g : Surface.Graph) (m : String) : IO Evidence := do
  match search g m with
  | .error why => throw (IO.userError s!"{m} failed {repr why}")
  | .ok ⟨e, r⟩ =>
    IO.println s!"PASS {m} {describe r}"
    return e

-- Keep the real closure and continuations. Fabricate only the claim
-- that the negated property has no possible initial product node.
def fake (f : Frame) : Evidence :=
  { f.base with properties := f.c.judged.map fun j =>
      (j.at_, j.duties.filterMap fun
        | .live _ => some (Dead.mk .leaf [] .done false)
        | _ => none) }

def controls : IO Unit := do
  let g ← fixture "rings.spock" ""
  let a ← positive g "short_ring"
  let b ← positive g "long_ring"
  requireTest "two states, three duties including duplicate" (a.states.count == 2 &&
    decide (keys a = [⟨5,0⟩, ⟨5,1⟩, ⟨5,2⟩]) &&
    a.filters == [(("constraints",3),"inside"), (("step_constraints",4),"changes")])
  requireTest "five states, moved properties, reversed filter kinds" (b.states.count == 5 &&
    decide (keys b = [⟨3,0⟩, ⟨3,1⟩]) &&
    b.filters == [(("step_constraints",5),"changes"), (("constraints",6),"inside")])
  refuse g "short_ring" "dropped filter" { a with filters := a.filters.drop 1 } .filters
  refuse g "short_ring" "changed position"
    { a with filters := (("constraints",2),"inside") :: a.filters.drop 1 } .filters
  refuse g "long_ring" "swapped filters" { b with filters := b.filters.reverse } .filters
  refuse g "short_ring" "dropped duplicate" { a with properties := a.properties.take 2 } .positions
  refuse g "short_ring" "reversed positions" { a with properties := a.properties.reverse } .positions
  refuse g "long_ring" "empty fairness" { b with fairness := [] } .fairness
  refuse g "short_ring" "incomplete closure" { a with states := .leaf } .start
  refuse g "short_ring" "missing last product" { a with properties := a.properties.map fun p =>
    if p.1.index == 2 then (p.1, []) else p } .product
  let (k, p :: rest) :: others := a.properties | throw (IO.userError "no first response")
  let (v, rows) :: _ := p.nodes.toList | throw (IO.userError "no pending goal")
  let repeated := Map.node .leaf v rows (.node .leaf v rows .leaf)
  refuse g "short_ring" "repeated product key"
    { a with properties := (k, { p with nodes := repeated } :: rest) :: others } .limit
  stop g "last_bad" .noProduct
  stop g "first_bad" .noProduct
  refuse g "last_bad" "good evidence against changed final goal" a .product
  refuse g "first_bad" "good evidence against changed first goal" b .product
  stop g "exits_required" .continuation
  refuse g "exits_required" "enabled action has only excluded successor" a .product
  let h ← fixture "controls.spock" ""
  let x ← positive h "separate"
  let y ← positive h "finished"
  refuse h "separate" "drop sole filter" { x with filters := [] } .filters
  refuse h "separate" "no continuation" { x with ways := .leaf } .continuation
  refuse h "common" "common change" x .condition
  refuse h "bad_goal" "faulting goal" y .condition
  stop h "siblings" (.selection .unsupported)

-- Only regression assertions know row numbers. Expectations recorded
-- before execution from REFERENCES87_31.tsv. No reference enters search.
def regress (id : Nat) {g m e} (r : Result g m e) : IO Unit := do
  if [241,242,243,244].contains id then throw (IO.userError s!"accepted false property {id}")
  if [239,240,245,246].contains id then
    let writes := id == 239 || id == 246
    let k : Occurrence := ⟨7, 0⟩
    let answer := Decision.conditional k (if writes then .impossible else .unknown)
    requireTest s!"{id} exact conditional scope" (decide (decision r = answer) &&
      e.states.count == 1363 && e.filters == [(("constraints",6),"constraint")] &&
      e.fairness.length == (if writes then 6 else 3) &&
      e.fairness.all (fun i => !i.strong && decide (i.at_ = ⟨4,0⟩)) && decide (keys e = [k]))
    refuse g m "missing bound instance" { e with fairness := e.fairness.drop 1 } .fairness
  if id == 275 then
    requireTest "275 both responses and both weak clauses" (decide (decision r = .temporal) &&
      e.states.count == 1182 && decide (keys e = [⟨5,0⟩]) &&
      e.properties.map (·.2.length) == [2] &&
      e.filters == [(("constraints",6),"no_retransmission"), (("step_constraints",7),"single_active_open")] &&
      decide (e.fairness = [⟨⟨8,0⟩,false,[],[]⟩, ⟨⟨8,1⟩,false,[],[]⟩]))
    refuse g m "dropped step filter" { e with filters := e.filters.take 1 } .filters
    refuse g m "exchanged clauses" { e with fairness := e.fairness.reverse } .fairness

def regression (id : Nat) : IO Unit := do
  let requests ← IO.FS.lines "requests.tsv"
  unless requests.size == 294 do throw (IO.userError "incomplete corpus")
  for (line, i) in requests.toList.zipIdx do
    if i + 1 != id then continue
    let [file, model] := line.splitOn "\t" | throw (IO.userError "bad request")
    let g ← fixture file
    let start ← IO.monoMsNow
    let prepared := frame g model
    let result := prepared.bind (searchFrom g model)
    let elapsed := (← IO.monoMsNow) - start
    let tag := s!"ROW {id} {file} {model} {elapsed}ms"
    match result with
    | .error why =>
      IO.println s!"{tag} refused {repr why}"
      if [239,240,245,246,275].contains id then throw (IO.userError s!"missing answer {id}")
      if [241,242,243,244].contains id then
        requireTest s!"{id} no proof for violated recurrence" (decide (why = .noProduct))
        let .ok f := prepared | throw (IO.userError "missing closure")
        refuse g model "false emptiness" (fake f) .product
    | .ok ⟨_, r⟩ =>
      IO.println s!"{tag} {describe r}"
      regress id r
    (← IO.getStdout).flush

def runCases (args : List String) : IO Unit := do
  match args with
  | [] => controls
  | [arg] =>
    let some id := arg.toNat? | throw (IO.userError "bad index")
    regression id
  | _ => throw (IO.userError "expected zero or one index")

end F0.V11.Compiled.FilteredHolds
