import SymHint
import V11Search
import V11ConstrainCert

/-!
# Questions of the synthesis loop

Untrusted, like `SymHint`, whose case search this uses. No proof may import it: it imports `SymHint`, and `SymAudit`
refuses a root that does. An answer decides only what `synth.py` tries next.

| Command | What it answers |
|---|---|
| `types` | the type of the state, the declarations, and the names of the invariants |
| `reach` | some states that a run reaches, each with the state before it |
| `relative` | which goals does every step from a state of the frame keep, and a step that breaks one |
| `further` | the same from states that are known to be reachable |
| `nearby` | failures of induction next to known states, for a frame and for each goal |
| `alive` | is some state of the frame a deadlock |
| `replay` | is this list of states a run from an admitted start, and what fails at its last state |

`relative` says `preserved`, `lost` with a step that the canonical evaluator has taken, or `unknown`. The last says that the
search gave up, and nothing about the goal.
-/

namespace F0.V11.Sym.Make.Probe
open Lean Surface

def orThrow {α} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (.userError e)

def save (path : String) (j : Json) : IO Unit := IO.FS.writeFile path (j.compress ++ "\n")

/-! ## Types -/

def names (e : Surface.Expr) : List String := match e with
  | .mk (.path ⟨xs, _⟩) _ => [String.intercalate "::" (xs.map (·.text))]
  | .mk (.seq es) _ => es.filterMap fun
    | .mk (.path ⟨xs, _⟩) _ => some (String.intercalate "::" (xs.map (·.text)))
    | _ => none
  | _ => []

def types (g : Graph) (m : String) : Except String Json := do
  let (env, t) ← stateType g m
  let (plan, _) ← prepare g m
  let .ok (_, items) := SourceSem.entryItems plan.view.graph | throw "unit"
  let .ok model := SourceSem.selectModel m items | throw "selection"
  let invariants := match SourceSem.setting (entriesOf model) "invariants" with
    | some (e, _) => names e
    | none => []
  let decls ← env.decls.zipIdx.mapM fun ((name, d), i) => do
    let rows ← match signature env i with
      | .ok rows => pure rows
      | .error _ => throw s!"the type {name}"
    let args := rows.map fun fs => Json.arr (fs.map fun (x, t) => Json.arr #[Json.str x, encTy t]).toArray
    let (kind, labels) : String × List String := match d with
      | .atoms ls => ("atoms", ls)
      | .struct _ => ("struct", [name])
      | .variant cs => ("variant", cs.map fun (c : CtorDecl) => c.name.text)
    pure (Json.mkObj [("name", name), ("kind", kind), ("labels", toJson labels), ("args", .arr args.toArray)])
  pure (.mkObj [("state", encTy t), ("decls", .arr decls.toArray), ("invariants", toJson invariants)])

/-! ## Reachable states -/

structure Found where
  states : Array V := #[]
  parents : Array (Option Nat) := #[]
  places : Std.TreeMap V Nat V.cmp := ∅
  /-- A state that fails a check of the model, with what fails. -/
  failed : Option (Nat × SourceSem.Failure) := none
  /-- Something had no result, so the states say less than they seem to. -/
  gap : Option String := none

def Found.add (s : Found) (from_ : Option Nat) (v : V) : Found × Nat :=
  match s.places.get? v with
  | some i => (s, i)
  | none => ({ s with states := s.states.push v, parents := s.parents.push from_,
                      places := s.places.insert v s.states.size }, s.states.size)

def Found.toJson (s : Found) : Json :=
  let parent : Option Nat → Json := fun
    | some i => .num i
    | none => .null
  let failed := match s.failed with
    | some (i, f) => Json.arr #[.num i, failureJson f]
    | none => .null
  .mkObj [("states", .arr (s.states.map enc)), ("parents", .arr (s.parents.map parent)),
    ("gap", (s.gap.map Json.str).getD .null), ("failed", failed)]

/-- The admitted successors of a state, all of them states of the run. -/
def Found.expand (c : Context) (s : Found) (i : Nat) (limit : Nat) : Found × List Nat :=
  let v := s.states[i]!
  match c.base.look v with
  | .ok (_, some f) => ({ s with failed := some (i, f) }, [])
  | .ok (ws, none) => ws.foldl (init := (s, [])) fun (s, out) w =>
    match c.lets (some v) w with
    | .ok true => if s.states.size ≥ limit && !s.places.contains w then (s, out) else
      let (s, k) := s.add (some i) w
      (s, k :: out)
    | .ok false => if c.base.sound w then (s, out) else ({ s with gap := some "an excluded state fails a check" }, out)
    | _ => ({ s with gap := some "a constraint has no result" }, out)
  | _ => ({ s with gap := some "a state has no result" }, [])

/-- Breadth first up to `broad` states, then random walks up to `limit`. `closed` says that nothing was left out. -/
def reach (c : Context) (limit broad seed : Nat) : Found × Bool := Id.run do
  let mut s : Found := {}
  for v in c.base.starts do
    if s.states.size < limit then if let .ok true := c.lets none v then s := (s.add none v).1
  let starts := s.states.size
  let mut i := 0
  while i < s.states.size && (s.states.size < broad || i < starts) && s.failed.isNone do
    s := (s.expand c i limit).1
    i := i + 1
  if s.failed.isSome then return (s, false)
  if i == s.states.size then return (s, s.gap.isNone && s.states.size < limit)
  let mut r := mkStdGen seed
  -- A walk that stays among known states finds nothing, so the number of walks has a limit too.
  for _ in List.range (4 * limit) do
    if s.states.size ≥ limit || s.failed.isSome || starts == 0 then break
    let (k, r') := randNat r 0 (starts - 1)
    r := r'
    let mut at_ := k
    for _ in List.range 64 do
      let (s', next) := s.expand c at_ limit
      s := s'
      if next.isEmpty then break
      let (k, r') := randNat r 0 (next.length - 1)
      r := r'
      at_ := next[k]?.getD at_
  return (s, false)

/-! ## Relative induction -/

def effort : Nat := 200

/-- `pieces` of the writer, but whether a part can fault is looked at for a few cases only. A part of which that is not known
stays behind its condition, so the conjunction is the same. For some invariants the writer takes longer for this than a question
takes for everything else. -/
partial def parts (q : Prog) (c : Cube) (shape : Sv) (wrap : Core → Core) (env : List Sv) (e : Core) :
    List Core :=
  let go := parts q c shape
  let safe := fun (es : List Core) => es.all fun e => !(faulty (sev q · budget [shape] e) effort c).1
  let ev := sev q c 200 env
  match e with
  | .ite a b (.lit (.bool false)) =>
    let alone := go wrap env b
    go wrap env a ++ if safe alone then alone else go (wrap ∘ fun e => .ite a e yes) env b
  | .ite a b (.lit (.bool true)) => go (wrap ∘ fun e => .ite a e yes) env b
  | .ite a (.lit (.bool true)) b => go (wrap ∘ fun e => .ite a yes e) env b
  | .all d b => match sElements c (ev d) with
    | .ok ss => match knowns c ss with
      | some vs => vs.flatMap fun v => go (wrap ∘ .let_ (.lit v)) (.val v :: env) b
      | none => [wrap e]
    | _ => [wrap e]
  | .let_ a b => match ev a with
    | .ok s => go (wrap ∘ .let_ a) (s :: env) b
    | _ => [wrap e]
  | .call f args => match sEvals ev args, nth q.funcs f, args.zipIdx.mapM (fun (a, i) => lift i 0 a) with
    | .ok ss, some b, some args =>
      go (wrap ∘ fun e => args.foldr .let_ e) (sFrame ss env) b
    | _, _, _ => [wrap e]
  | .op .not [.exists_ d b] => go wrap env (.all d (.op .not [b]))
  | .op .not [.op .not [a]] => go wrap env a
  | .op .not [.ite a (.lit (.bool true)) b] =>
    let alone := go wrap env (.op .not [b])
    go wrap env (.op .not [a]) ++ if safe alone then alone else go (wrap ∘ fun e => .ite a yes e) env (.op .not [b])
  | .lit (.bool true) => []
  | e => [wrap e]

/-- As `hintOf`, but the conjuncts of a goal are always predicates, never facts of the cube, because the cube is assumed.
Each predicate comes with the invariant that it is a part of. -/
def hintFor (q : Program) (shape : Sv) (sk : Skeleton) (assumed : Nat) : Hint × List Nat := Id.run do
  let truth := fun (e : Core) (c : Cube) => (sev q.prog c budget [shape] e).bind (Sv.truth c)
  let mut cube : Cube := ⟨sk.doms.toList, sk.facts.toList⟩
  let mut funcs := q.prog.funcs
  let mut preds := []
  let mut from_ := []
  let mut seen := []
  for (f, nth) in q.invariants.zipIdx do
    for e in parts q.prog cube shape id [shape] (.call f [.var 0]) do
      let text := (encCore e).compress
      if nth < assumed then
        if seen.contains text then continue
        seen := text :: seen
        match bounds cube (truth e) with
        | some fs => cube := { cube with facts := cube.facts ++ fs }; continue
        | none => pure ()
      preds := preds ++ [(Table.hint, funcs.length)]
      from_ := from_ ++ [nth]
      funcs := funcs ++ [e]
  ({ shape, cube, q := { q.prog with funcs }, preds }, from_)

/-- Follow each successor that the constraints admit until every goal is known to hold of it. -/
partial def arriving (paired : Bool) (goals : List (Table × Nat)) (x : Ctx) (p : Sv) : Make (Case Unit) := do
  let j ← job
  let (args, s) ← match paired, p.fields x.cube with
    | false, _ => pure ([p], p)
    | true, some (_, [a, s]) => pure ([a, s], s)
    | true, _ => stop "a step is no pair" x
  let filters := j.c.filters.map fun k => (k.pred, [s], [Core.var 0])
  let steps := if paired then j.c.steps.map fun k => (k.pred, args, [Core.var 0, Core.var 1]) else []
  for (f, env, vars) in filters ++ steps do
    match (sev (j.T .model) x.cube budget env (.call f vars)).bind (Sv.truth x.cube) with
    | .ok true => pure ()
    -- An excluded successor is no state of a run, and a fault is for the writer to find.
    | .ok false | .fault => return .leaf ()
    | .need w =>
      let some m ← moveFor w | stop "stuck: constraint" x
      for y in m.cases j.T x do
        if (← dead y).isNone then let _ ← arriving paired goals y p
      return .leaf ()
  for ((tb, f), i) in goals.zipIdx do
    if (← whyTrue x tb f s none none).isNone then
      if (← close x).isSome then return .leaf ()
      stop "a goal is lost" x (some i)
  return .leaf ()

/-- Follow each successor until it is known not to be this state. A step hardly changes a state, so nearly every question
is about a cell that the state answers. -/
partial def avoiding (paired : Bool) (w : V) (x : Ctx) (p : Sv) : Make (Case Unit) := do
  let j ← job
  let s ← match paired, p.fields x.cube with
    | false, _ => pure p
    | true, some (_, [_, s]) => pure s
    | true, _ => stop "a step is no pair" x
  match x.cube.same sameDepth s (.val w) with
  | .ok false | .fault => return .leaf ()
  | .ok true => if (← close x).isSome then return .leaf () else stop "a goal is lost" x (some 0)
  | .need q =>
    let some m ← moveFor q | stop "stuck: state" x
    for y in m.cases j.T x do
      if (← dead y).isNone then let _ ← avoiding paired w y p
    return .leaf ()

def avoidingState (paired : Bool) (w : V) : Goal Unit where
  land := avoiding paired w
  weight := fun _ => 1
  holds := fun _ _ _ => pure true

def keepingGoals (paired : Bool) (goals : List (Table × Nat)) : Goal Unit where
  land := arriving paired goals
  weight := fun _ => 1
  holds := fun _ _ _ => pure true

/-- A step from a state of the frame to one on which a goal does not hold, by the canonical evaluator. -/
def broken (j : Job) (goals : List (Table × Nat)) (v : V) : Option V :=
  if (breaks j v).isSome || !holds (j.c.lets none v) then none else
  match j.c.base.look v with
  | .ok (ws, _) => ws.find? fun w => holds (j.c.lets (some v) w) && goals.any fun (tb, f) =>
    match eval (j.T tb) budget [] (.call f [.lit w]) with
    | .ok (.bool b) => !b
    | _ => false
  | _ => none

/-- Does every step from the frame keep these goals, if they hold of its source? -/
partial def relative (c : Context) (h : Hint) (sk : Skeleton) (o : Options) (tries : Nat) (assumed goals : List (Table × Nat))
    (state : Option V := none) : IO Json := do
  let h := { h with preds := assumed ++ goals }
  let failed ← IO.mkRef none
  let j : Job := {
    c, h, names := sk.names, labels := #[], frames := ← IO.mkRef #[]
    known := ← IO.mkRef (Array.replicate h.preds.length none), limit := o.limit, guards := o.guards, fresh := o.fresh
    log := false, piece := o.piece, judged := none, pin := o.pin, phase := "step", failed, sets := false, own := o.own
    divided := ← IO.mkRef none }
  let x := source c h
  if (← (dead x).run j).isSome then return .mkObj [("status", "unknown"), ("why", "the frame holds nowhere")]
  let paired := !c.steps.isEmpty
  try
    let goal := match state with
      | some w => avoidingState paired w
      | none => keepingGoals paired goals
    let _ ← (acting goal x [] (stepFuel c) [h.shape] (stepAct c)).run j
    return .mkObj [("status", "preserved")]
  catch e =>
    -- As in the writer, a question about division can require a new source cell.
    -- Rebuild the context and all its frames with that quotient before trying again.
    if let some q ← j.divided.get then
      return ← relative c { h with quots := h.quots ++ [q] } sk o tries assumed goals state
    let some (branch, y) ← failed.get | return .mkObj [("status", "unknown"), ("why", (toString e).take 300 |>.toString)]
    let found ← IO.mkRef none
    let _ ← (assignments (← IO.mkRef tries) y fun value => do
      let v := h.shape.inst value
      match broken j goals v with
      | some w => found.set (some (v, w)); return true
      | none => return false).run j
    match ← found.get with
    | some (v, w) => return .mkObj [("status", "lost"), ("state", enc v), ("successor", enc w)]
    | none => return .mkObj [("status", "unknown"), ("why", (branch.getObjVal? "obligation").toOption.getD .null)]

/-! ## Without the writer

For a model on which the writer reaches its limit before it closes or loses a branch. `nearby` changes a few cells of known
states and looks at one step with the canonical evaluator. `alive` asks the case search of the writer for the deadlock
alone. A failure that they find is as concrete as one of the writer's. To find nothing says nothing. -/

def jobOf (c : Context) (h : Hint) (sk : Skeleton) (o : Options) (phase : String) : IO Job := do
  pure { c, h, names := sk.names, labels := #[], frames := ← IO.mkRef #[]
         known := ← IO.mkRef (Array.replicate h.preds.length none), limit := o.limit, guards := o.guards, fresh := o.fresh
         log := false, piece := o.piece, judged := none, pin := o.pin, phase, failed := ← IO.mkRef none, sets := false
         own := o.own, divided := ← IO.mkRef none }

def ctiJson (why : String) (breaks : Option Nat) (v : V) (w : Option V) : Json :=
  .mkObj [("why", why), ("breaks", match breaks with | some i => .num i | none => .null), ("state", enc v),
    ("successor", (w.map enc).getD .null)]

/-- The cells of a state in the skeleton. -/
def cellsOf (h : Hint) (v : V) : Option (Array V) :=
  let nil : Cube := ⟨[], []⟩
  match fitting nil h.shape (.val v) (Array.replicate h.cube.doms.length none) with
  | .ok σ => ((seating nil h.cube.doms σ).mapM fun (s : Option Sv) => s.bind (Sv.known nil)).map (·.toArray)
  | _ => none

/-- One change of up to `most` cells. An integer without a list of values moves by a little. -/
def changed (doms : Array Dom) (cells : Array V) (most : Nat) (r : StdGen) : Array V × StdGen := Id.run do
  let mut (cells, r) := (cells, r)
  let (n, r') := randNat r 1 most
  r := r'
  for _ in List.range n do
    let (i, r') := randNat r 0 (doms.size - 1)
    let (k, r'') := randNat r' 0 1000000
    r := r''
    match doms[i]? with
    | some (.fin vs) => cells := cells.setIfInBounds i ((vs[k % vs.length]?).getD (.bool false))
    | some .int => if let some (.int z) := cells[i]? then cells := cells.setIfInBounds i (.int (z + (k % 7 : Nat) - 3))
    | _ => pure ()
  (cells, r)

/-- For the frame and for each goal a first failure of induction, by the place of the invariant in the hint.
With no goals, a caller that needs only one failure can stop at the first witness. -/
def nearby (c : Context) (h : Hint) (sk : Skeleton) (o : Options) (from_ : List Nat) (assumed tries seed : Nat)
    (states : List V) (first : Bool) : IO Json := do
  let parts := h.preds.zip from_
  let frame := parts.filter (·.2 < assumed)
  let goals := ((parts.map (·.2)).eraseDups.filter (· ≥ assumed)).map fun g => (g, (parts.filter (·.2 == g)).map (·.1))
  let j ← jobOf c { h with preds := frame.map (·.1) } sk o "step"
  let whole ← jobOf c h sk o "step"
  let truth := fun (goal : List (Table × Nat)) (v : V) => goal.all fun (tb, f) =>
    holds (match eval (whole.T tb) budget [] (.call f [.lit v]) with
      | .ok (.bool b) => .ok b
      | _ => .fault)
  let bases := (states.filterMap (cellsOf h)).toArray
  if bases.isEmpty then return .mkObj [("tried", .num 0), ("inside", .num 0), ("own", .arr #[]), ("lost", .arr #[])]
  let doms := h.cube.doms.toArray
  let mut r := mkStdGen seed
  let mut own : List Json := []
  let mut kinds : List (String × Option Nat) := []
  let mut lost : List (Nat × Json) := []
  let mut inside := 0
  let mut tried := 0
  for _ in List.range tries do
    tried := tried + 1
    let (k, r') := randNat r 0 (bases.size - 1)
    let (cells, r'') := changed doms bases[k]! 4 r'
    r := r''
    let v := h.shape.inst fun i => cells[i]?.getD (.bool false)
    if (breaks j v).isSome || !holds (c.lets none v) then continue
    inside := inside + 1
    if let some (why, p, w) := witness j v then
      let at_ := p.bind fun i => (frame[i]?).map (·.2)
      unless kinds.contains (why, at_) do
        kinds := (why, at_) :: kinds
        own := ctiJson why at_ v w :: own
        if first && goals.isEmpty then break
    let open_ := goals.filter fun (g, goal) => !lost.any (·.1 == g) && truth goal v
    unless open_.isEmpty do
      if let .ok (ws, _) := c.base.look v then
        for w in ws do
          if holds (c.lets (some v) w) then
            for (g, goal) in open_ do
              unless lost.any (·.1 == g) || truth goal w do
                lost := (g, ctiJson "a step breaks the goal" (some g) v (some w)) :: lost
  return .mkObj [("tried", .num tried), ("inside", .num inside), ("own", .arr own.reverse.toArray),
    ("lost", .arr (lost.reverse.map (·.2)).toArray)]

/-- Can some state of the frame be stuck? -/
partial def alive (c : Context) (h : Hint) (sk : Skeleton) (o : Options) (tries : Nat) : IO Json := do
  let j ← jobOf c h sk o "own"
  let x := source c h
  if !c.base.deadlock then return .mkObj [("status", "preserved")]
  try
    let _ ← (living x).run j
    return .mkObj [("status", "preserved")]
  catch e =>
    if let some q ← j.divided.get then
      return ← alive c { h with quots := h.quots ++ [q] } sk o tries
    let some (branch, y) ← j.failed.get | return .mkObj [("status", "unknown"), ("why", .str ((toString e).take 300 |>.toString))]
    let found ← IO.mkRef none
    let _ ← (assignments (← IO.mkRef tries) y fun value => do
      let v := h.shape.inst value
      if (breaks j v).isSome || !holds (c.lets none v) then return false
      match c.base.look v with
      | .ok (_, some .deadlock) => found.set (some v); return true
      | _ => return false).run j
    match ← found.get with
    | some v => return .mkObj [("status", "lost"), ("state", enc v)]
    | none => return .mkObj [("status", "unknown"), ("why", (branch.getObjVal? "obligation").toOption.getD .null)]

def valuesIn (path : String) : IO (List V) := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok (.arr vs) => orThrow (vs.toList.mapM V.ofJson)
  | _ => throw (.userError s!"{path}: no list of states")

/-- Numbers beside the options of the writer. -/
structure Asked where
  assumed : Nat := 0
  /-- Stop at the first preserved goal in relative, or the first frame failure in nearby without goals. -/
  first : Bool := false
  tries : Nat := 4000
  seed : Nat := 1
  options : Options := {}

def Asked.read (a : Asked) (text : String) : Except String Asked := do
  match text.splitOn "=" with
  | ["assumed", n] => match n.toNat? with | some n => pure { a with assumed := n } | none => throw text
  | ["tries", n] => match n.toNat? with | some n => pure { a with tries := n } | none => throw text
  | ["seed", n] => match n.toNat? with | some n => pure { a with seed := n } | none => throw text
  | ["first", n] => pure { a with first := n == "1" }
  -- What only the certificate of a refinement or of step properties needs is no question for a step.
  | ["edges", _] | ["maps", _] => pure a
  | _ => pure { a with options := ← a.options.read text }

def context (graph model : String) : IO Context := do
  match readC (← graphFile graph) model with
  | .ok c => pure c
  | .error e => throw (.userError (Search.describe e))

/-- Breadth first from states that a run reaches, which the caller has shown. -/
def further (graph model states out : String) (limit : Nat) : IO Unit := do
  let c ← context graph model
  let mut s : Found := {}
  for v in ← valuesIn states do s := (s.add none v).1
  let mut i := 0
  while i < s.states.size && s.states.size < limit && s.failed.isNone do
    s := (s.expand c i limit).1
    i := i + 1
  save out s.toJson

def reached (graph model out : String) (limit broad seed : Nat) : IO Unit := do
  let c ← context graph model
  let (s, closed) := reach c limit broad seed
  save out (s.toJson.mergeObj (.mkObj [("closed", .bool closed), ("starts", .num c.base.starts.length)]))

/-- One line for each invariant of the hint after the assumed ones, then one for each state, that no step should reach.
An answer is said as soon as it is known, so that a search that is stopped keeps those before it. -/
def relatives (what graph model hintGraph hintModel states : String) (a : Asked) : IO Unit := do
  let o := a.options
  let g ← graphFile graph
  let c ← stubOf g model
  let q ← stubOf (← graphFile hintGraph) hintModel
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, v) ← firstStart c init (o.sets > 0)
  let (shape, sk) ← orThrow <| do
    let (env, t) ← stateType g model
    (skeleton env o.cap o.span o.seq o.ints t v "s").run { single := o.single, observed := o.observed }
  let (h, from_) := hintFor q.base shape sk a.assumed
  let parts := h.preds.zip from_
  let assumed := (parts.filter (·.2 < a.assumed)).map (·.1)
  let say := fun (j : Json) => do
    IO.println j.compress
    (← IO.getStdout).flush
  if what == "nearby" then
    return ← say (← nearby c h sk o from_ a.assumed a.tries a.seed (← valuesIn states) a.first)
  if what == "alive" then return ← say (← alive c { h with preds := assumed } sk o a.tries)
  for i in List.range (q.base.invariants.length - a.assumed) do
    let goals := (parts.filter (·.2 == a.assumed + i)).map (·.1)
    let answer ← relative c h sk o a.tries assumed goals
    say answer
    if a.first && (answer.getObjValAs? String "status").toOption == some "preserved" then break
  if states != "-" then
    for w in ← valuesIn states do
      let avoid := (Table.hint, h.q.funcs.length)
      let h := { h with q := { h.q with funcs := h.q.funcs ++ [.op .ne [.var 0, .lit w]] } }
      say (← relative c h sk o a.tries assumed [avoid] (some w))

/-- The states come first one first. Only a run from an admitted start that ends in a failure writes a certificate, in the
format that the kernel replays. -/
def replay (graph model trace out : String) : IO Unit := do
  let c ← context graph model
  let tr := (← valuesIn trace).reverse
  let some last := tr.head? | throw (.userError "empty trace")
  match c.base.look last with
  | .ok (_, some f) =>
    if brokenC c tr f then
      save out (Certificate.mk model (some f) tr).toJson
      IO.println s!"violation\t{tr.length}\t{(failureJson f).compress}"
    else IO.println "no run"
  | .ok (_, none) => IO.println (if c.passes tr then s!"run\t{tr.length}" else "no run")
  | _ => IO.println "no result"

def main (args : List String) : IO UInt32 := do
  match args with
  | [what, graph, model, out] =>
    unless what == "types" do throw (.userError what)
    save out (← orThrow (types (← graphFile graph) model))
  | what :: graph :: model :: rest => match what, rest with
    | "reach", [out, limit, broad, seed] => reached graph model out limit.toNat! broad.toNat! seed.toNat!
    | "further", [states, out, limit] => further graph model states out limit.toNat!
    | "replay", [trace, out] => replay graph model trace out
    | "relative", hintGraph :: hintModel :: states :: rest | "nearby", hintGraph :: hintModel :: states :: rest
    | "alive", hintGraph :: hintModel :: states :: rest =>
      relatives what graph model hintGraph hintModel states (← orThrow (rest.foldlM Asked.read {}))
    | _, _ => throw (.userError what)
  | _ => throw (.userError "usage: types | reach | further | relative | nearby | alive | replay")
  return 0

end F0.V11.Sym.Make.Probe
