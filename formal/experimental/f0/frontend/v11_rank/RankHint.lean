import RankSym
import RankRefute
import SymHint

/-!
# A writer for the certificates of `RankSym`

It makes the hint again as `SymHint` does, from the same options, and looks for the three certificates of a ranking
with the search of `SymHint`. Nothing here is trusted and no proof may import it.

    <graph> <model> <hint graph> <hint model> <cert.json> <ranking> <out> [option=number ...]

`cert.json` is what `SymHint` wrote. The ranking has to be about the same skeleton, so another one is refused here
rather than in the kernel.

    breach <graph> <model> <ranking> <limit> <out>

goes through at most `limit` reachable states instead, and writes where each kind of obligation first fails. This is
for the controls, and `RankRefute` checks what it finds.
-/

namespace F0.V11.Sym.Make
open Lean Surface

instance : Enc Rest := ⟨fun | .idle t u => at_ 0 [enc t, enc u] | .goes t ps u => at_ 1 [enc t, enc ps, enc u]⟩
instance : Enc Close := ⟨fun
  | .same => at_ 0 []
  | .kept t => at_ 1 [enc t]
  | .drop b l => at_ 2 [enc b, enc l]
  | .bar ls b l => at_ 3 [enc ls, enc b, enc l]⟩
instance : Enc Lower := ⟨fun | .same => at_ 0 [] | .falls ls ts t => at_ 1 [enc ls, enc ts, enc t]⟩
instance {δ} [Enc δ] : Enc (Track δ) := ⟨fun t => at_ 0 [enc t.run, enc t.subs]⟩
instance : Enc RankCert := ⟨fun t => at_ 0 [enc t.rest, enc t.near, enc t.help]⟩

def weights (ts : List Total) : Nat := (ts.map Total.weight).sum

def Rest.weight : Rest → Nat
  | .idle t u => 3 + weights [t, u]
  | .goes t ps u => 10 + ps.length + weights [t, u]

def Close.weight : Close → Nat
  | .same => 3
  | .kept t => 3 + weights [t]
  | .drop b l => 3 + weights (l :: b)
  | .bar ls b l => 3 + weights (l :: ls ++ b)

def Lower.weight : Lower → Nat
  | .same => 3
  | .falls ls ts t => 3 + weights (t :: ls ++ ts)

/-- The value of a Boolean expression over the property's table, if the cells give it. -/
def asked (x : Ctx) (env : List Sv) (e : Core) : Make (Sx Bool) := do
  return (sev ((← job).T .steps) x.cube budget env e).bind (Sv.truth x.cube)

/-- Go on in the cases of the best of these questions. Without one the context has to be empty. -/
def onward {α} (what : String) (x : Ctx) (ws : List Want) (go : Ctx → Make (Case α)) : Make (Case α) := do
  match ← narrowed x ws with
  | some (m, kids) => .move m <$> kids.mapM fun (y, d) => match d with
    | some d => pure (.move d [])
    | none => go y
  | none => match ← close x with
    | some t => pure t.into
    | none => stop what x

def needs {α} : Sx α → List Want
  | .need w => [w]
  | _ => []

/-- Why a state is in order by itself. A path of the helper has to lower the rank or to leave the region. -/
partial def resting (r : Ranked) (x : Ctx) (s : Sv) : Make (Case Rest) := do
  let j ← job
  let whole := fun (x : Ctx) => do
    match ← total .steps (some true) x budget [s] (restCore r) with
    | some t => pure (some t)
    | none => pure none
  let idle ← asked x [s] (idleCore r)
  if let .ok true := idle then
    let some t ← whole x | return ← onward "natural: a predicate or the rank" x [] (resting r · s)
    return .leaf (.idle t .leaf)
  let wants ← IO.mkRef (needs idle)
  let T := j.T
  let down := fun (w : Sv) => (sev (T .steps) x.cube budget [s, w] (downCore r)).bind (Sv.truth x.cube)
  let found ← path j.c.base.prog x.cube wants (← IO.mkRef 100000) down [] budget [s] (.call r.helper [.var 0])
  if let some ps := found then
    if let some t ← whole x then return .leaf (.goes t ps .leaf)
    return ← onward "natural: a predicate or the rank" x (← wants.get) (resting r · s)
  onward "node or edge: no step of the helper lowers the rank" x (← wants.get) (resting r · s)

/-- The constraints hold up to the first one that does not, or what to ask to know. -/
def verdicts (x : Ctx) (env : List Sv) (args : List Core) : List Constraint → Make (List Total × Option (Constraint × Sx Bool))
  | [] => return ([], none)
  | k :: ks => do
    match ← total .model (some true) x budget env (.call k.pred args) with
    | some t =>
      let (ts, rest) ← verdicts x env args ks
      return (t :: ts, rest)
    | none => return ([], some (k, (sev ((← job).T .model) x.cube budget env (.call k.pred args)).bind (Sv.truth x.cube)))

/-- Why a step of the model is in order. -/
partial def closing (r : Ranked) (x : Ctx) (p : Sv) : Make (Case Close) := do
  let j ← job
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a s
  if let .ok true := same then return .leaf .same
  let near ← asked x [a, s] (nearCore r)
  if near matches .ok false | .fault then pure () else
    if let some t ← total .steps (some true) x budget [a, s] (nearCore r) then return .leaf (.kept t)
  -- The step may be none of the constrained system.
  let (ls, out) ← verdicts x [s] [.var 0] j.c.filters
  let (bs, out) ← match out with
    | some (k, v) =>
      if let some l ← total .model (some false) x budget [s] (.call k.pred [.var 0]) then return .leaf (.drop ls l)
      pure ([], some (k, v))
    | none => verdicts x [a, s] [.var 0, .var 1] j.c.steps
  if let some (k, _) := out then if ls.length == j.c.filters.length then
    if let some l ← total .model (some false) x budget [a, s] (.call k.pred [.var 0, .var 1]) then
      return .leaf (.bar ls bs l)
  let what := match ← asked x [a, s] (.ite (fromAt r 0) (.ite (fromAt r 1) fine (toAt r 1)) fine) with
    | .ok true => "edge: a step raises the rank"
    | .ok false => "stay: a step leaves the region and does not reach the goal"
    | _ => "a step may leave the region or raise the rank"
  onward what x (needs same ++ needs near ++ (out.map fun o => needs o.2).getD []) (closing r · p)

/-- Why a step of the helper is in order. -/
partial def lowering (r : Ranked) (x : Ctx) (p : Sv) : Make (Case Lower) := do
  let j ← job
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a s
  if let .ok true := same then return .leaf .same
  let down ← asked x [a, s] (downCore r)
  if down matches .ok false | .fault then
    return ← onward "edge: a step of the helper does not lower the rank" x (needs same) (lowering r · p)
  let some t ← total .steps (some true) x budget [a, s] (downCore r)
    | onward "edge: a step of the helper may not lower the rank" x (needs same ++ needs down) (lowering r · p)
  let (ls, out) ← verdicts x [s] [.var 0] j.c.filters
  let (ts, out) ← match out with
    | some o => pure ([], some o)
    | none => verdicts x [a, s] [.var 0, .var 1] j.c.steps
  match out with
  | none => return .leaf (.falls ls ts t)
  | some (k, v) =>
    onward s!"agree: the constraint in function {k.pred} may stop a step of the helper" x (needs same ++ needs v) (lowering r · p)

def resting' (r : Ranked) : Goal Rest where
  land := resting r
  weight := Rest.weight
  holds := fun x s t => do let j ← job; return restGoal j.T j.c r x s t

def closing' (r : Ranked) : Goal Close where
  land := closing r
  weight := Close.weight
  holds := fun x s t => do let j ← job; return pairGoal j.T (closes j.T j.c r) x s t

def lowering' (r : Ranked) : Goal Lower where
  land := lowering r
  weight := Lower.weight
  holds := fun x s t => do let j ← job; return pairGoal j.T (lowers j.T j.c r) x s t

instance : Enc Kind := ⟨fun k => at_ k.ctorIdx []⟩

def Kind.all : List Kind := [.answers, .runs, .natural, .node, .edge, .stay, .sub, .agree]

def Kind.name (k : Kind) : String := ((toString (repr k)).splitOn ".").getLast!

/-- The path to a state, the last state first. -/
abbrev Trail := V × List V

/-- Breadth first, with the first failure of each kind. The last part says whether every reachable state was seen. -/
partial def breaches (r : Ranked) (c : Context) (limit : Nat) :
    IO (List (Kind × Trail × V) × Nat × Bool) := do
  let mut seen : Std.HashSet String := {}
  let mut todo : Array Trail := #[]
  for s in c.base.starts do
    if begins c s && !seen.contains (showV s) then
      seen := seen.insert (showV s)
      todo := todo.push (s, [])
  let mut found : List (Kind × Trail × V) := []
  let mut i := 0
  while i < todo.size && i < limit do
    let (v, trail) := todo[i]!
    i := i + 1
    let next := c.base.edges v
    let near := v :: next ++ moves r c v
    for k in Kind.all do
      if found.any (·.1 == k) then continue
      if let some w := near.find? (lacks r c v · k) then found := found ++ [(k, (v, trail), w)]
    for w in next do
      if goes c v w && !seen.contains (showV w) then
        seen := seen.insert (showV w)
        todo := todo.push (w, v :: trail)
  return (found, i, i == todo.size)

def breachMain (args : List String) : IO UInt32 := do
  let [graph, model, number, limit, out] := args | throw (.userError "usage: breach graph model ranking limit out")
  let some place := number.toNat? | throw (.userError "the ranking is a number")
  let some limit := limit.toNat? | throw (.userError "the limit is a number")
  let g ← graphFile graph
  let .ok (_, r) := rankedOf g model place | throw (.userError "the ranking does not load")
  let .ok c := readC g model | throw (.userError "the model does not load")
  let (found, states, all) ← breaches r c limit
  let one := fun ((k, (v, trail), w) : Kind × Trail × V) =>
    let path := (v :: trail).reverse
    (Kind.name k, Json.mkObj [("kind", enc k), ("start", enc (path.headD v)), ("path", enc path.tail), ("at", enc v), ("to", enc w)])
  IO.FS.writeFile out ((Json.mkObj ([("states", states), ("all", .bool all), ("kinds", .mkObj (found.map one))])).compress ++ "\n")
  return 0

/-- The ranking must use the same invariant as the safety writer. -/
def rankWith (args : List String) (adjust : Hint → Hint)
    (reader : Graph → String → Nat → Except Refusal (Rankings × Ranked) := rankedOf) : IO UInt32 := do
  if let "breach" :: rest := args then return ← breachMain rest
  let graph :: model :: hintGraph :: hintModel :: cert :: number :: out :: rest := args
    | throw (.userError "usage: graph model hintGraph hintModel cert ranking out [option=number ...]")
  let opts ← match rest.foldlM Options.read {} with
    | .ok o => pure o
    | .error e => throw (.userError s!"option {e}")
  let some place := number.toNat? | throw (.userError "the ranking is a number")
  let g ← graphFile graph
  let c ← stubOf g model
  let q ← stubOf (← graphFile hintGraph) hintModel
  let (rs, r) ← match reader g model place with
    | .ok e => pure e
    | .error (.admission w) => throw (.userError s!"ranking: {w}")
    | .error (.gap (.name w)) => throw (.userError s!"ranking: no {w}")
    | .error (.gap (.frame w)) => throw (.userError s!"ranking: {w}")
    | .error _ => throw (.userError "ranking: it does not load")
  let some init := Loads.initOf g model | throw (.userError "no init")
  let begin_ ← IO.monoMsNow
  let (_, v) ← firstStart c init (opts.sets > 0)
  let (shape, sk) ← match do
      let (env, t) ← stateType g model
      (skeleton env opts.cap opts.span opts.seq opts.ints t v "s").run { single := opts.single, observed := opts.observed } with
    | .ok r => pure r
    | .error e => throw (.userError e)
  let (h, labels, places) := hintOf c.base q.base shape sk opts.marks
  let h := adjust h
  -- The safety proof may have quotients, which are its own.
  let plain := fun (j : Json) => match j with
    | .arr xs => Json.arr (xs.extract 0 5)
    | j => j
  let .ok wrote := Json.parse (← IO.FS.readFile cert) >>= (·.getObjVal? "hint") | throw (.userError "no hint")
  let (h, labels) ← if plain wrote == plain (enc h) then pure (h, labels) else do
    let (joined, names) := withSources h labels (splitSources c.base q.base h places)
    if plain wrote != plain (enc joined) then throw (.userError "another hint than that of the safety proof")
    pure (joined, names)
  let h := { h with steps := r.table, quots := [] }
  let failed ← IO.mkRef none
  let steps := fun (h : Hint) (divided : IO.Ref (Option (Int × Atom))) => do
    -- The phase is one in which a quotient gets a cell.
    let base : Job := {
      c, h, names := sk.names, labels := labels.toArray, frames := ← IO.mkRef #[]
      known := ← IO.mkRef (Array.replicate h.preds.length none), limit := opts.limit
      guards := opts.guards, fresh := opts.fresh, log := opts.log > 0, piece := opts.piece
      judged := none, pin := opts.pin, phase := "edges", failed, sets := opts.sets > 0, own := opts.own, divided }
    let guarded := fun {α : Type} (name : String) (m : Make α) => (try m.run base catch e => do
      if let some (branch, _) ← failed.get then
        IO.FS.writeFile (out ++ ".failure") ((branch.mergeObj (.mkObj [("phase", name)])).pretty ++ "\n")
      throw e : IO α)
    let x := source c h
    if let some m ← (dead x).run base then
      throw (.userError s!"the invariant holds nowhere: {(enc m).compress}")
    let rest ← guarded "rest" (acting (resting' r) x [] budget [h.shape] (.ret (.var 0)))
    IO.println s!"rest\t{(← IO.monoMsNow) - begin_}"
    let help ← guarded "help" (acting (lowering' r) x [] (budget + 1) [h.shape] (paired r.helper))
    IO.println s!"help\t{(← IO.monoMsNow) - begin_}"
    let near ← guarded "near" (acting (closing' r) x [] (budget + 1) [h.shape] (paired c.base.next))
    IO.println s!"near\t{(← IO.monoMsNow) - begin_}"
    pure (rest, near, help)
  unless offers c.base.prog r.helper deep 0 (.call c.base.next [.var 0]) do
    IO.FS.writeFile (out ++ ".failure")
      ((Json.mkObj [("phase", "part"), ("obligation", "sub_action: next does not call the helper")]).pretty ++ "\n")
    throw (.userError "sub_action: next does not call the helper")
  let mut h := h
  let mut result := none
  while result.isNone do
    let divided ← IO.mkRef none
    try result := some (← steps h divided)
    catch e =>
      let some q ← divided.get | throw e
      h := { h with quots := h.quots ++ [q] }
  let some (rest, near, help) := result | throw (.userError "no certificate")
  let (rest, restSubs, restParts) := inPieces Rest.weight opts.piece rest
  let (near, nearSubs, nearParts) := inPieces Close.weight opts.piece near
  let (help, helpSubs, helpParts) := inPieces Lower.weight opts.piece help
  let t : RankCert := ⟨⟨rest, restSubs⟩, ⟨near, nearSubs⟩, ⟨help, helpSubs⟩⟩
  let j := Json.mkObj [("model", model), ("ranking", place), ("property", r.source.property),
    ("settings", .arr #[rs.fairness, rs.properties, rs.position]), ("listed", .arr (rs.listed.map Json.str).toArray),
    ("entries", rs.entries.length), ("quots", enc h.quots), ("rank", enc t), ("restParts", enc restParts),
    ("nearParts", enc nearParts), ("helpParts", enc helpParts)]
  IO.FS.writeFile out (j.compress ++ "\n")
  return 0

def rankMain (args : List String) : IO UInt32 :=
  let (adjust, args) := declaredArgs args
  rankWith args adjust

end F0.V11.Sym.Make
