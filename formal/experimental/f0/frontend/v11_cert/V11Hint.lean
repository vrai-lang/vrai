import V11Slice
import V11Witness
import V11Load
import Std.Data.TreeMap

/-!
# Untrusted hints

Turns the Rust engine's state set into a table, and finds the slot of every successor in it.
It explores nothing: a successor outside the engine's set ends the run, unless the constraints
rightly exclude it. A trace is read by `V11Witness` and written as a certificate, with the place
of every step. No proof imports this module or `V11Witness`, and `V11FastAudit` rejects a root
that depends on either.
-/

namespace F0.V11.Hint
open Lean Fast

private partial def readValue (rows : Nat → Except String (List (List Ty))) (t : Ty) (j : Json) :
    Except String V := do
  let .obj fields := j | throw "engine value"
  let [(tag, x)] := fields.toList | throw "engine value"
  let all := fun (t : Ty) (j : Json) => do (← j.getArr?).toList.mapM (readValue rows t)
  let row := fun (ts : List Ty) (j : Json) => do
    let js := (← j.getArr?).toList
    unless ts.length == js.length do throw "arity"
    (ts.zip js).mapM fun (t, j) => readValue rows t j
  let payload := fun (d i : Nat) (j : Json) => do
    let some ts := nth (← rows d) i | throw "constructor"
    row ts j
  match t, tag, x with
  | .bool, "Bool", .bool b => pure (.bool b)
  | .int, "Int", .num ⟨z, 0⟩ | .nat, "Int", .num ⟨z, 0⟩ | .range .., "Int", .num ⟨z, 0⟩ => pure (.int z)
  | .float w, "Float", j => readFloat w j
  | .rat, "Rational", j => do
    readRatPair (← j.getObjValAs? Int "num") (← j.getObjValAs? Int "den")
  | .opt _, "Ctor", .arr #[_, .num 0, vs] => do pure (.con 0 (← row [] vs))
  | .opt t, "Ctor", .arr #[_, .num 1, vs] => do pure (.con 1 (← row [t] vs))
  | .res t _, "Ctor", .arr #[_, .num 0, vs] => do pure (.con 0 (← row [t] vs))
  | .res _ e, "Ctor", .arr #[_, .num 1, vs] => do pure (.con 1 (← row [e] vs))
  | .data _, "Atom", .arr #[_, i] => pure (.con (← fromJson? i) [])
  | .data d, "Ctor", .arr #[_, i, vs] => do
    let i ← fromJson? i
    pure (.con i (← payload d i vs))
  | .data d, "Struct", .arr #[_, vs] => do pure (.con 0 (← payload d 0 vs))
  | .tuple ts, "Tuple", vs => do pure (.con 0 (← row ts vs))
  | .set t, "Set", vs | .seq t, "Seq", vs => do pure (.list (← all t vs))
  | .map k v, "Map", .arr entries => .list <$> entries.toList.mapM fun
    | .arr #[a, b] => do pure (.con 0 [← readValue rows k a, ← readValue rows v b])
    | _ => throw "map entry"
  | _, _, _ => throw s!"engine value {tag}"

/-- Values of `spock check --certificate`, which carry tags, against their declared type. A float is
`[width, bits]`, and another width than the declared one is refused. -/
def value (env : Env) : Ty → Json → Except String V :=
  -- Every state uses the same declarations. Resolve each payload once
  -- on first use, so unused declarations can never cause a failure.
  let resolve := fun d => (typed (signature env d)).map fun rs => rs.map fun fs => fs.map (·.2)
  let schemas := env.decls.toArray.mapIdx fun d _ => Thunk.mk fun _ => resolve d
  let rows := fun (d : Nat) => match schemas[d]? with
    | some r => r.get
    | none => resolve d
  readValue rows

def engineStates (g : Surface.Graph) (m : String) (j : Json) : Except String (List V) := do
  let (env, t) ← stateType g m
  (← (← (← j.getObjVal? "certificate").getObjVal? "nodes").getArr?).toList.mapM (value env t)

/-- The slot of every state, in table order. -/
partial def number (low bit : Nat) : Tree → List (V × Nat)
  | .leaf => []
  | .node l v r => number low (2 * bit) l ++ (v, low + bit) :: number (low + bit) (2 * bit) r

/-- `table <graph> <model> <engine.json>` writes `cert.json` and prints the number of states,
of initial states and the milliseconds that a sample of states took. -/
def writeTable (graph model engine : String) : IO UInt32 := do
  let c ← load graph model
  let p := c.base
  let states ← IO.ofExcept (Json.parse (← IO.FS.readFile engine) >>= engineStates (← graphFile graph) model)
  let states := (states.toArray.qsort fun v w => v.cmp w == .lt).toList
  let cert : Certificate := ⟨model, none, states⟩
  IO.FS.writeFile "cert.json" (cert.toJson.compress ++ "\n")
  let sample := (List.range 40).filterMap fun i => states[i * states.length / 40]?
  let begin_ ← IO.monoMsNow
  let mut clean := 0
  for v in sample do
    if let .ok (_, none) := p.look v then clean := clean + 1
  IO.println s!"scope\t{scopeText p.scope}"
  IO.println s!"constraints\t{settings c}"
  IO.println s!"table\t{states.length}\t{p.starts.length}\t{((← IO.monoMsNow) - begin_ + 1) * 1000 / sample.length}"
  unless clean == sample.length do throw (.userError "a sampled state is not clean")
  return 0
where
  load (graph model : String) : IO Context := do
    match readC (← graphFile graph) model with
    | .ok c => pure c
    | .error _ => throw (.userError "the model does not load")
  settings (c : Context) : String := String.intercalate "," <|
    c.constraints.map fun k => s!"{k.source.setting.1}@{k.source.setting.2}"
  scopeText : F0.Canonical.Coverage → String
    | .full => "-"
    | .projected excluded pending =>
      let path := fun (p : List String) => String.intercalate "::" p
      String.intercalate "," (excluded.map (fun (k, i) => s!"{k}@{i}") ++
        pending.map fun (i, a, b) => s!"refines@{i}:{path a}:{path b}")

/-- The hints of some slices of `cert.json`, and with the first slice those of the initial states. -/
def writeSlotsOf (c : Context) (depth first count : Nat) : IO Unit := do
  let p := c.base
  let all := build (← certificate "cert.json").states
  let seats := number 0 1 all
  let index := Std.TreeMap.ofList seats V.cmp
  -- A step constraint can stop a step to a state of the table, so slot 0 depends on the source.
  let seat (from_ : Option V) (w : V) : IO Nat := match index.get? w, c.steps.isEmpty || admitted c from_ w with
    | some n, true => pure n
    | _, _ => if !c.constraints.isEmpty && outside c from_ w then pure 0
      else throw (.userError "a successor is outside the engine's state set")
  let hint (v : V) : IO (List Nat) := match p.look v with
    | .ok (ws, none) => ws.mapM (seat (some v))
    | .ok (_, some _) => throw (.userError "a state fails")
    | _ => throw (.userError "a state has a gap")
  if first == 0 then
    IO.FS.writeFile "starts.json" (toJson (← p.starts.mapM (seat none))).compress
  for i in List.range' first count do
    let at_ := String.ofList ((List.range depth).reverse.map fun b => if i.testBit b then '1' else '0')
    let sub := fun (s : String) => all.sub (s.toList.map fun c => if c == '0' then 0 else 1)
    let states := (number 0 1 (sub at_)).map (·.1)
    let after ← (separator at_).mapM fun mid => match sub mid with
      | .node _ v _ => hint v
      | .leaf => throw (.userError "separator")
    let hints : Hints := { count := states.length, slots := ← states.mapM hint, after }
    IO.FS.writeFile s!"slots_{at_}.json" (toJson hints).compress

/-- `slots <graph> <model> <depth> <first> <count>` does so for a model of an exported graph. -/
def writeSlots (graph model : String) (depth first count : Nat) : IO UInt32 := do
  writeSlotsOf (← writeTable.load graph model) depth first count
  return 0

/-- `trace <graph> <model> <report.json>` writes the engine's trace as `cert.json` and the place
of each step, last first, as `places.json`. The failure is the one that Lean finds in the last
state, not the one that the engine names. -/
def writeTrace (graph model report : String) : IO UInt32 := do
  let c ← writeTable.load graph model
  let p := c.base
  let tr ← engineTrace (← graphFile graph) model report
  let some last := tr.head? | throw (.userError "an empty trace")
  unless c.constraints.isEmpty || c.passes tr do
    throw (.userError "the constraints stop the search before the end of the trace")
  let .ok (some failure) := p.diagnostic last | throw (.userError "the last state does not fail")
  let places ← (tr.zip tr.tail).mapM fun (w, v) => match p.look v with
    | .ok (ws, none) => match ws.findIdx? (w.same ·) with
      | some i => pure i
      | none => throw (.userError "a step is not one of the model")
    | _ => throw (.userError "a state before the last is not clean")
  IO.FS.writeFile "cert.json" ((Certificate.mk model (some failure) tr).toJson.compress ++ "\n")
  IO.FS.writeFile "places.json" (toJson places).compress
  IO.println s!"scope\t{writeTable.scopeText p.scope}"
  IO.println s!"constraints\t{writeTable.settings c}"
  IO.println s!"trace\t{tr.length}\t{(failureJson failure).compress}"
  return 0

/-- `pieces <graph> <model> <count>` cuts the first choice of `init` into runs of values that
take about as long as each other, and prints for each its first value, its number of values, its
first state and its number of states. -/
def writePieces (graph model : String) (count : Nat) : IO UInt32 := do
  let c ← writeTable.load graph model
  let p := c.base
  let (_, choice) ← IO.ofExcept (Loads.choiceOf (← graphFile graph) model p)
  let mut found : Array (Nat × Nat) := #[]
  for v in choice.values do
    let begin_ ← IO.monoNanosNow
    let .done vs false := choice.run p.prog [v] | throw (.userError "init does not run through")
    let states := vs.length
    found := found.push (states, (← IO.monoNanosNow) - begin_ + 1)
  let share := found.foldl (· + ·.2) 0 / max 1 count + 1
  let mut (i, n, a, k, time) := (0, 0, 0, 0, 0)
  for (states, nanos) in found do
    if n > 0 && time + nanos > share then
      IO.println s!"piece\t{i}\t{n}\t{a}\t{k}"
      (i, n, a, k, time) := (i + n, 0, a + k, 0, 0)
    (n, k, time) := (n + 1, k + states, time + nanos)
  IO.println s!"piece\t{i}\t{n}\t{a}\t{k}"
  return 0

def main : List String → IO UInt32
  | ["table", graph, model, engine] => writeTable graph model engine
  | ["slots", graph, model, depth, first, count] =>
    writeSlots graph model depth.toNat! first.toNat! count.toNat!
  | ["trace", graph, model, report] => writeTrace graph model report
  | ["pieces", graph, model, count] => writePieces graph model count.toNat!
  | _ => throw (.userError "usage: table GRAPH MODEL ENGINE | pieces GRAPH MODEL COUNT | trace GRAPH MODEL REPORT | slots GRAPH MODEL DEPTH FIRST COUNT")

end F0.V11.Hint
