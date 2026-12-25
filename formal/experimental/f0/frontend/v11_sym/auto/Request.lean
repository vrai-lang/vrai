import Probe
import RankSym
import RankingStatementV11

/-!
# What a request asks for

Untrusted, like `Probe`. This reads one source graph and the name of one model, and says what `propose.py` may use:
what the claim can cover, what the state is made of, and which predicates the source has. Nothing else is an input, and
no name decides anything: names are only written down so that the claim and the hint can say them.

| Command | What it says |
|---|---|
| `read` | the settings that a claim leaves out, the parts that a symbolic proof can cover, and the shape of the state |
| `sample` | a bounded number of states that runs of the source reach |
| `judge` | for each invariant of a hint the first of these states on which it does not hold |
-/

namespace F0.V11.Sym.Make.Request
open Lean Surface SourceSem

/-- What the skeleton of the state asks of the options of the writer. -/
structure Shape where
  /-- The most values of a part that has to be listed. -/
  listed : Nat := 1
  /-- A part has more values than may be listed. -/
  wide : Bool := false
  /-- The widest range, whether one is the key of a map or the element of a set, and whether the state has integers without
  a bound. -/
  range : Nat := 0
  keyed : Bool := false
  unbounded : Bool := false
  sequences : Bool := false
  /-- A sequence of integers that no range bounds. -/
  integers : Bool := false

/-- Follows `skeleton`: what has a term of its own needs nothing, and the rest is listed. -/
partial def shape (env : Env) (most : Nat) (t : Ty) : StateM Shape Unit := do
  let listed := fun (t : Ty) => match valuesOf env most t with
    | some vs => modify fun s => { s with listed := max s.listed vs.length }
    | none => modify fun s => { s with wide := true }
  match t with
  | .data d => match signature env d with
    | .ok [fs@(_ :: _)] => for (_, t) in fs do shape env most t
    | _ => listed t
  | .tuple ts@(_ :: _) => for t in ts do shape env most t
  | .map k v =>
    if let .range .. := k then modify fun s => { s with keyed := true }
    shape env most v
  | .int | .nat => modify fun s => { s with unbounded := true }
  | .range a b => modify fun s => { s with range := max s.range (b - a + 1).toNat }
  | .set e =>
    if let .range .. := e then modify fun s => { s with keyed := true }
    listed e
  | .seq e =>
    modify fun s => { s with sequences := true }
    match e with
    | .int => modify fun s => { s with integers := true }
    | e => listed e
  | t => listed t

def isBool : TypeExpr → Bool
  | .mk (.path p []) _ => p.segments.map (·.text) == ["Bool"]
  | _ => false

/-- The predicates of a state that the source has: methods of the state type that take nothing else. -/
def predicates (env : Env) (owner : String) : List String :=
  env.funcs.filterMap fun c =>
    let f := c.item
    if c.owner == owner && f.params.isEmpty && f.typeParams.isEmpty && !f.isSpec && f.selfParam.any (·.mode == .move) &&
      isBool f.ret then some f.name.text else none

def places (xs : List (String × Nat)) : Json := .arr (xs.map fun (k, i) => .arr #[.str k, .num i]).toArray

/-- Why a symbolic proof cannot cover the step properties, for a reader of the log. -/
def refused (g : Graph) (m : String) : String := match readSR (fun _ _ => .done [.bool false] false) g m with
  | none => "not listed"
  | some (_, .gap w) => Search.describe (.gap w)
  | some (_, .stop w) => Search.describe (.stop w)
  | some (_, .ok _) => "no place of init"

def read (g : Graph) (m : String) (most : Nat) : Except String Json := do
  let (plan, filters) ← prepare g m
  let (env, t) ← stateType g m
  let .data d := t | throw "the state is no struct"
  let some (owner, _) := env.decls[d]? | throw "the state has no declaration"
  let .ok (_, items) := entryItems plan.view.graph | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  let ((), s) := (shape env most t).run {}
  let steps : Json := match judgedOf g m with
    | .ok e => .num e.setting.position
    | .error _ => .null
  let maps : Json := match placedOf g m with
    | .ok (standings, r :: rs) =>
      if standings.all (fun s => decide (s.2 = .selected)) && (r :: rs).all (·.at_.position == r.at_.position) then
        .num r.at_.position else .null
    | _ => .null
  let why := match judgedOf g m with
    | .ok _ => "-"
    | .error _ => refused g m
  let entries := match rankingsOf plan m with
    | .ok rs => rs.entries.length
    | .error _ => 0
  let ranks := (List.range entries).filterMap fun k => match rankedOf g m k with
    | .ok (rs, r) => some (Json.mkObj [("index", .num k), ("open", places (RankingStatementV11.uncovered plan rs r.source))])
    | .error _ => none
  let init := match setting (entriesOf model) "init" with
    | some (e, _) => Probe.names e
    | none => []
  let inductive_ := match setting (entriesOf model) "inductive" with
    | some (e, _) => Probe.names e
    | none => []
  pure (.mkObj [("omitted", places (SourceDraft.omitted plan)), ("constraints", places (filters.map (·.setting))),
    ("steps", steps), ("steps_refused", .str why), ("maps", maps), ("ranks", .arr ranks.toArray), ("owner", owner),
    ("predicates", toJson (predicates env owner)), ("inductive", toJson inductive_),
    ("init", toJson init), ("listed", .num s.listed), ("wide", .bool s.wide), ("range", .num s.range), ("keyed", .bool s.keyed), ("unbounded", .bool s.unbounded),
    ("sequences", .bool s.sequences), ("integers", .bool s.integers)])

/-- Breadth first up to `broad` states, then `walks` random walks from starts, up to `limit` states. -/
def reach (c : Context) (limit broad walks seed : Nat) : Probe.Found × Bool := Id.run do
  let mut s : Probe.Found := {}
  for v in c.base.starts do
    if s.states.size < broad then if let .ok true := c.lets none v then s := (s.add none v).1
  let starts := s.states.size
  let mut i := 0
  while i < s.states.size && (s.states.size < broad || i < min starts walks) && s.failed.isNone do
    s := (s.expand c i limit).1
    i := i + 1
  if s.failed.isSome || starts == 0 then return (s, false)
  if i == s.states.size then return (s, s.gap.isNone && s.states.size < broad)
  let mut r := mkStdGen seed
  for _ in List.range walks do
    let (k, r') := randNat r 0 (starts - 1)
    r := r'
    let mut at_ := k
    for _ in List.range 64 do
      if s.states.size ≥ limit || s.failed.isSome then return (s, false)
      let (s', next) := s.expand c at_ limit
      s := s'
      if next.isEmpty then break
      let (k, r') := randNat r 0 (next.length - 1)
      r := r'
      at_ := next[k]?.getD at_
  return (s, false)

/-- States that runs of the source reach. With `one` only the first start is looked at, for a model whose starts are too many
to list. Then the states are never all of them. -/
def sample (graph model out : String) (limit broad walks seed : Nat) (one : Bool) : IO Unit := do
  let c ← if one then
      let g ← graphFile graph
      let c ← stubOf g model
      let some init := Loads.initOf g model | throw (.userError "no init")
      let (_, v) ← firstStart c init true
      pure { c with base := { c.base with starts := [v] } }
    else Probe.context graph model
  let (s, closed) := reach c limit broad walks seed
  let starts := if one then limit else c.base.starts.length
  Probe.save out (s.toJson.mergeObj (.mkObj [("closed", .bool (closed && !one)), ("starts", .num starts)]))

/-- One line for each invariant of the hint: the place of the first state on which it is not true, or null. -/
def judge (hintGraph hintModel states : String) : IO Unit := do
  let q ← stubOf (← graphFile hintGraph) hintModel
  let vs ← Probe.valuesIn states
  for f in q.base.invariants do
    let bad := vs.findIdx? fun v => match eval q.base.prog budget [] (.call f [.lit v]) with
      | .ok (.bool true) => false
      | _ => true
    IO.println (match bad with | some i => toString i | none => "null")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["read", graph, model, most, out] =>
    Probe.save out (← Probe.orThrow (read (← graphFile graph) model most.toNat!))
  | ["sample", graph, model, out, limit, broad, walks, seed, starts] =>
    sample graph model out limit.toNat! broad.toNat! walks.toNat! seed.toNat! (starts == "one")
  | ["judge", hintGraph, hintModel, states] => judge hintGraph hintModel states
  | _ => throw (.userError "usage: read | sample | judge")
  return 0

end F0.V11.Sym.Make.Request
