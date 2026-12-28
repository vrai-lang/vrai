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
| `parts` | the numbers of the state that have a range, and whether a step draws an integer that is no key |
| `numbers` | the integers that `init`, `next` and the invariants reach |
| `sample` | a bounded number of states that runs of the source reach |
| `judge` | for each invariant of a hint the first of these states on which it does not hold |
-/

namespace F0.V11.Sym.Make.Request
open Lean Surface SourceSem

/-- What the skeleton of the state asks of the options of the writer. -/
structure Shape where
  /-- The most values of a part that has to be listed. -/
  listed : Nat := 1
  /-- Field positions that need a candidate domain from the sample. Map keys share the same field layout. -/
  wide : List (List Nat) := []
  maps : Bool := false
  /-- The widest range, whether one is the key of a map or the element of a set, and whether the state has integers without
  a bound. -/
  range : Nat := 0
  keyed : Bool := false
  unbounded : Bool := false
  sequences : Bool := false
  /-- A sequence of integers that no range bounds. -/
  integers : Bool := false

/-- Follows `skeleton`: what has a term of its own needs nothing, and the rest is listed. -/
partial def shape (env : Env) (most : Nat) (t : Ty) (path : List Nat := []) : StateM Shape Unit := do
  let listed := fun (vs : Option (List V)) => match vs with
    | some xs => modify fun s => { s with listed := max s.listed xs.length }
    | none => modify fun s => { s with wide := path :: s.wide }
  let domain : RowDomain → StateM Shape Unit := fun
    | .fin vs => listed (some vs)
    | .range a b => modify fun s => { s with range := max s.range (b - a + 1).toNat }
    | .int => modify fun s => { s with unbounded := true }
  let rows : Option (List RowField) → StateM Shape Unit := fun fields => do
    let some fields := fields | listed none
    for f in fields do
      modify fun s => { s with listed := max s.listed (f.keys.getD []).length }
      domain f.dom
  match t with
  | .data d => match signature env d with
    | .ok [fs@(_ :: _)] => for ((_, t), i) in fs.zipIdx do shape env most t (path ++ [i])
    | _ => listed (cellValues env most t)
  | .tuple ts@(_ :: _) => for (t, i) in ts.zipIdx do shape env most t (path ++ [i])
  | .map k v =>
    modify fun s => { s with maps := true }
    if let .range .. := k then modify fun s => { s with keyed := true }
    if let .int := v then
      if let some variants := slotCases env most k then
        modify fun s => { s with listed := max s.listed variants.length }
        variants.flatten.forM domain
    if let some variants := mapCases env most v then
      modify fun s => { s with listed := max s.listed variants.length }
      for vs in variants.flatten do listed (some vs)
    else shape env most v (path ++ [0])
  | .int | .nat => modify fun s => { s with unbounded := true }
  | .range a b => modify fun s => { s with range := max s.range (b - a + 1).toNat }
  | .set e =>
    if let .range .. := e then modify fun s => { s with keyed := true }
    let fields := rowFields env most e true
    if (wideRange most e).isSome then shape env most e path
    else if (boundedRows fields).isSome then rows fields
    else if let some (rows, cols) := membershipAxes env most e then
      modify fun s => { s with listed := max s.listed (max rows.length cols.length) }
    else if let some vs := valuesOf env most e <|> constantMembers env most e then listed (some vs)
    else rows fields
  | .seq e =>
    modify fun s => { s with sequences := true }
    if let some variants := slotCases env most e then
      modify fun s => { s with listed := max s.listed variants.length }
      return ← variants.flatten.forM domain
    match e with
    | .int => modify fun s => { s with integers := true }
    | e => match cellValues env most e with
      | some vs => listed (some vs)
      | none => if (wideRange most e).isSome then shape env most e path else rows (rowFields env most e false)
  | t => listed (cellValues env most t)

def isBool : TypeExpr → Bool
  | .mk (.path p []) _ => p.segments.map (·.text) == ["Bool"]
  | _ => false

/-- The predicates of a state that the source has: methods of the state type that take nothing else. -/
def predicates (env : Env) (owner : String) : List String :=
  env.funcs.filterMap fun c =>
    let f := c.item
    if c.owner == owner && f.params.isEmpty && f.typeParams.isEmpty && !f.isSpec && f.selfParam.any (·.mode == .move) &&
      isBool f.ret then some f.name.text else none

partial def intsIn : V → List Int
  | .int z => [z]
  | .con _ vs | .list vs => vs.flatMap intsIn
  | .bool _ => []

/-- The functions and actions that were read, and the integers in them. -/
structure Numbers where
  funcs : List Nat := []
  acts : List Nat := []
  ints : List Int := []
  /-- The domains of integers from which an action takes one. -/
  draws : List Core := []

/-- An expression makes a list of integers: a range, or one that is written down. -/
partial def manyInts : Core → Bool
  | .op (.range _) _ => true
  | .lit (.list vs) => vs.length > 1 && vs.all isInt
  | .op _ es => es.any manyInts
  | .ite _ a b => manyInts a || manyInts b
  | .let_ a b => manyInts a || manyInts b
  | _ => false

mutual
partial def inCore (p : Prog) : Core → StateM Numbers Unit
  | .lit v => modify fun s => { s with ints := intsIn v ++ s.ints }
  | .op _ es | .con _ es | .list es => es.forM (inCore p)
  | .ite a b c => do inCore p a; inCore p b; inCore p c
  | .let_ a b | .all a b | .exists_ a b | .choose a b | .collect a b => do inCore p a; inCore p b
  | .call f es => do es.forM (inCore p); inFunc p f
  | .match_ e arms => do
    inCore p e
    for (_, g, b) in arms do
      g.forM (inCore p)
      inCore p b
  | .store _ e => inCore p e
  | .enabled a => inAct p a
  | .var _ | .unused => pure ()
partial def inAct (p : Prog) : Act → StateM Numbers Unit
  | .ret e => inCore p e
  | .require e a | .let_ e a => do inCore p e; inAct p a
  | .any e a => do
    if manyInts e then modify fun s => { s with draws := e :: s.draws }
    inCore p e
    inAct p a
  | .ite e a b => do inCore p e; inAct p a; inAct p b
  | .arms as => as.forM (inAct p)
  | .call f es => do
    es.forM (inCore p)
    unless (← get).acts.contains f do
      modify fun s => { s with acts := f :: s.acts }
      (nth p.acts f).forM (inAct p)
  | .bind a b => do inAct p a; inAct p b
  | .match_ _ e arms => do
    inCore p e
    for (_, g, b) in arms do
      g.forM (inCore p)
      inAct p b
  | .unused => pure ()
partial def inFunc (p : Prog) (f : Nat) : StateM Numbers Unit := do
  unless (← get).funcs.contains f do
    modify fun s => { s with funcs := f :: s.funcs }
    (nth p.funcs f).forM (inCore p)
end

/-- The integers that `init`, `next` and the invariants reach. A constant of the model has its value here. -/
def numbers (c : Context) (init : Option Nat) : List Int :=
  let ((), s) := (do
    init.forM fun i => inAct c.base.prog (.call i [])
    inAct c.base.prog (.call c.base.next [])
    c.base.invariants.forM (inFunc c.base.prog)).run {}
  (s.ints.mergeSort (· ≤ ·)).eraseReps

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
  -- The safety view leaves this setting out. Its entries can suggest predicates, never assumptions.
  let inductive_ := match setting (plan.view.metadata.excluded.map (·.1)) "inductive" with
    | some (e, _) => Probe.names e
    | none => []
  -- `prepare` has removed both kinds of filters. Only state filters are predicates on one state.
  let limits := filters.filterMap fun f => match f.kind with
    | .state => some s!"{owner}::{f.name}"
    | .step => none
  -- A claim that leaves a request open says what it asks for, as `coverageOf` does.
  let text (p : Path) : Json := .str ("::".intercalate (p.segments.map (·.text)))
  let pending := plan.pending.map fun r => Json.arr #[.num r.position, text r.request.spec, text r.request.map]
  pure (.mkObj [("omitted", places (SourceDraft.omitted plan)), ("pending", .arr pending.toArray), ("constraints", places (filters.map (·.setting))),
    ("steps", steps), ("steps_refused", .str why), ("maps", maps), ("ranks", .arr ranks.toArray), ("owner", owner),
    ("predicates", toJson (predicates env owner)), ("inductive", toJson inductive_), ("limits", toJson limits),
    ("init", toJson init), ("listed", .num s.listed), ("wide", toJson s.wide), ("range", .num s.range), ("keyed", .bool s.keyed), ("unbounded", .bool s.unbounded),
    ("hasMaps", .bool s.maps), ("sequences", .bool s.sequences), ("integers", .bool s.integers)])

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

/-- What a walk through `init` has: the steps that it may still take, the generator that draws one branch of each choice, or
none to take all of them in order, and what it does with a state. -/
structure Walk where
  prog : Prog
  left : IO.Ref Nat
  draw : Option (IO.Ref StdGen)
  give : V → IO Unit

/-- The branches of a choice that this walk takes. -/
def Walk.each {α} (w : Walk) (xs : List α) (f : α → IO Unit) : IO Unit := do
  match w.draw with
  | none => for x in xs do if (← w.left.get) > 0 then f x
  | some r =>
    if xs.isEmpty then return
    let (k, r') := randNat (← r.get) 0 (xs.length - 1)
    r.set r'
    if let some x := xs[k]? then f x

/-- The states of an action, as `runStep` has them, but one at a time. So what is not looked at costs nothing, and an element
of `maps(keys, values)` is one choice for each key. -/
partial def Walk.go (w : Walk) (s : List (Nat × List V × Act)) (n : Nat) (env : List V) (a : Act) : IO Unit := do
  if (← w.left.get) == 0 then return
  w.left.modify (· - 1)
  let k + 1 := n | throw (.userError "init: fuel")
  let ev := eval w.prog k env
  let on := fun {α} (r : Res α) (f : α → IO Unit) => match r with
    | .ok x => f x
    | .fault => throw (.userError "init faults")
    | .gap _ => throw (.userError "init has no result")
  let truth := fun (r : Res V) (f : Bool → IO Unit) => on r fun
    | .bool b => f b
    | _ => throw (.userError "init: no condition")
  match a with
  | .ret e => on (ev e) fun v => match s with
    | [] => w.give v
    | (m, env', b) :: s => w.go s m (v :: env') b
  | .require e a => truth (ev e) fun b => if b then w.go s k env a else pure ()
  | .let_ e a => on (ev e) fun v => w.go s k (v :: env) a
  | .ite e a b => truth (ev e) fun t => w.go s k env (if t then a else b)
  | .any (.op .maps [ks, vs]) a =>
    on (elements (ev ks)) fun ks => on (elements (ev vs)) fun vs =>
      let rec keys : List V → List V → IO Unit
        | [], made => w.go s k (.list made.reverse :: env) a
        | key :: ks, made => do
          if (← w.left.get) == 0 then return
          w.left.modify (· - 1)
          w.each vs fun v => keys ks (pairOf key v :: made)
      keys ks []
  | .any d a => on (elements (ev d)) fun vs => w.each vs fun v => w.go s k (v :: env) a
  | .arms as => w.each as fun a => w.go s k env a
  | .call f args => on (evals ev args) fun vs => match nth w.prog.acts f with
    | some b => w.go s k (frame vs []) b
    | none => throw (.userError "init: no action")
  | .bind a b => w.go ((k, env, b) :: s) k env a
  | .match_ part e arms => on (ev e) fun v => on (select (eval w.prog k) v env arms) fun
    | some (env', b) => w.go s k env' b
    | none => if part then pure () else throw (.userError "init: no arm")
  | .unused => throw (.userError "init: unused")

/-- Starts of the source, and whether they are all. Up to `steps` steps list them in order. If that is not enough, as many
steps draw them. No clock decides which. -/
def startsOf (c : Context) (init steps broad seed : Nat) : IO (List V × Bool) := do
  let found ← IO.mkRef (#[] : Array V)
  let left ← IO.mkRef steps
  let give := fun v => found.modify (·.push v)
  let act : Act := .call init []
  Walk.go { prog := c.base.prog, left, draw := none, give } [] budget [] act
  if (← left.get) > 0 then return ((← found.get).toList, true)
  found.set #[]
  left.set steps
  let w : Walk := { prog := c.base.prog, left, draw := some (← IO.mkRef (mkStdGen seed)), give }
  for _ in List.range (broad * broad) do
    if (← left.get) > 0 && (← found.get).size < broad then w.go [] budget [] act
  let kept := (← found.get).toList.filter fun v => holds (c.lets none v)
  if kept.isEmpty then
    let (_, v) ← firstStart c init true
    return ([v], false)
  return (kept, false)

/-- The numbers of the source, as a list. -/
def saidNumbers (graph model out : String) : IO Unit := do
  let g ← graphFile graph
  Probe.save out (.arr ((numbers (← stubOf g model) (Loads.initOf g model)).map fun z => Json.num (.fromInt z)).toArray)

/-- What the skeleton of the state has to decide for each number with a range, in the order of the bits of `single`: how many
values it has, and whether its range is also that of a part whose values are fixed one by one, such as the keys of a map. -/
def parts (graph model out : String) (options : List String) : IO Unit := do
  let opts ← Probe.orThrow (options.foldlM Options.read {})
  let g ← graphFile graph
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, v) ← firstStart c init (opts.sets > 0)
  let (_, sk) ← Probe.orThrow do
    let (env, t) ← stateType g model
    (skeleton env opts.cap opts.span opts.seq opts.ints t v "s").run { observed := opts.observed }
  let ((), s) := (inAct c.base.prog (.call c.base.next [])).run {}
  -- A domain that depends on the state may be any, so it counts.
  let drawn := s.draws.any fun d => match elements (eval c.base.prog budget [] d) with
    | .ok vs => vs.length > 1 && amounts sk.fixed.toList vs
    | _ => true
  let numbers := sk.numbers.map fun (_, a, b) => Json.arr #[.num (.fromInt (b - a + 1)), .bool (sk.fixed.contains (a, b))]
  Probe.save out (.mkObj [("numbers", .arr numbers), ("drawn", .bool drawn)])

/-- One example entry per initial key, and the shortest row. A shorter row can make
a key optional even when it occurs in every state of the breadth-first sample. -/
structure InitialMap where
  shortest : Nat
  entries : Std.TreeMap V V V.cmp := ∅

structure Extent where
  length : Nat := 0
  greatest : Nat := 0
  maps : Std.TreeMap (List Nat) InitialMap := ∅

def remember (path : List Nat) (ps : List V) (most : Nat) : StateM Extent Unit := do
  let n := ps.length
  let row := ((← get).maps.get? path).getD { shortest := n }
  let mut entries := row.entries
  for p in ps do
    if entries.size > most then break
    if let .con _ [k, _] := p then
      if !entries.contains k then entries := entries.insert k p
  modify fun s => { s with maps := s.maps.insert path ⟨min n row.shortest, entries⟩ }

/-- Include admitted starts outside the sample. Follow the same field paths as the writer:
a tuple or structure has one path per field, and all values of a map share a path. -/
partial def extent (env : Env) (inside : Bool) (t : Ty) (v : V) (most : Nat)
    (path : Option (List Nat)) : StateM Extent Unit := do
  let row := fun (ts : List Ty) (vs : List V) (at_ : Option (List Nat)) =>
    (ts.zip vs).zipIdx.forM fun ((u, w), i) => extent env inside u w most (at_.map (· ++ [i]))
  match t, v with
  | .data d, .con i vs =>
    if let .ok rows := signature env d then
      if let some fs := rows[i]? then row (fs.map (·.2)) vs (if rows.length == 1 then path else none)
  | .tuple ts, .con _ vs => row ts vs path
  | .opt u, .con _ vs | .set u, .list vs => vs.forM fun x => extent env inside u x most none
  | .map _ u, .list ps =>
    if let some at_ := path then remember at_ ps most
    for p in ps do
      if let .con _ [_, w] := p then extent env inside u w most (path.map (· ++ [0]))
  | .seq u, .list vs =>
    modify fun s => { s with length := max s.length vs.length }
    vs.forM fun x => extent env true u x most none
  | _, .int x => if inside then modify fun s => { s with greatest := max s.greatest x.toNat }
  | _, _ => pure ()

/-- States that runs of the source reach. -/
def sample (graph model out : String) (limit broad walks seed steps most : Nat) : IO Unit := do
  let g ← graphFile graph
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (vs, all) ← startsOf c init steps broad seed
  let c := { c with base := { c.base with starts := vs } }
  let (s, closed) := reach c limit broad walks seed
  let (env, t) ← Probe.orThrow (stateType g model)
  let path := if vs.length > broad then some [] else none
  let ((), sizes) := (do
    for v in vs do
      if holds (c.lets none v) then extent env false t v most path
    s.states.forM fun v => extent env false t v most none).run {}
  let maps := sizes.maps.toList.filterMap fun (at_, row) =>
    if row.entries.size > most then none else
      some (Json.arr #[toJson at_, .num row.shortest, .arr (row.entries.toList.map (·.2.toJson)).toArray])
  Probe.save out (s.toJson.mergeObj (.mkObj [("closed", .bool (closed && all)), ("all", .bool all),
    ("starts", .num vs.length), ("length", .num sizes.length), ("greatest", .num sizes.greatest),
    ("initialMaps", .arr maps.toArray)]))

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
  | ["sample", graph, model, out, limit, broad, walks, seed, steps, most] =>
    sample graph model out limit.toNat! broad.toNat! walks.toNat! seed.toNat! steps.toNat! most.toNat!
  | "parts" :: graph :: model :: out :: options => parts graph model out options
  | ["numbers", graph, model, out] => saidNumbers graph model out
  | ["judge", hintGraph, hintModel, states] => judge hintGraph hintModel states
  | _ => throw (.userError "usage: read | parts | numbers | sample | judge")
  return 0

end F0.V11.Sym.Make.Request
