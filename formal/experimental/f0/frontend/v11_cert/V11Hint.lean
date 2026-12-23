import V11Induct
import V11Witness
import Std.Data.TreeMap

/-!
# Untrusted hints

Turns the Rust engine's state set into a table, and finds the slot of every successor in it.
It explores nothing: a successor outside the engine's set ends the run. No proof imports this
module, and `V11FastAudit` rejects a root that depends on it.
-/

namespace F0.V11.Hint
open Lean Fast

/-- The slot of every state, in table order. -/
partial def number (low bit : Nat) : Tree → List (V × Nat)
  | .leaf => []
  | .node l v r => number low (2 * bit) l ++ (v, low + bit) :: number (low + bit) (2 * bit) r

/-- `table <graph> <model> <engine.json>` writes `cert.json` and prints the number of states,
of initial states and the milliseconds that a sample of states took. -/
def writeTable (graph model engine : String) : IO UInt32 := do
  let p ← load graph model
  let states ← IO.ofExcept (Json.parse (← IO.FS.readFile engine) >>= engineStates)
  let states := (states.toArray.qsort fun v w => v.cmp w == .lt).toList
  let cert : Certificate := ⟨model, none, states⟩
  IO.FS.writeFile "cert.json" (cert.toJson.compress ++ "\n")
  let sample := (List.range 40).filterMap fun i => states[i * states.length / 40]?
  let begin_ ← IO.monoMsNow
  let mut clean := 0
  for v in sample do
    if let .ok (_, none) := p.look v then clean := clean + 1
  IO.println s!"scope\t{scopeText p.scope}"
  IO.println s!"table\t{states.length}\t{p.starts.length}\t{((← IO.monoMsNow) - begin_ + 1) * 1000 / sample.length}"
  unless clean == sample.length do throw (.userError "a sampled state is not clean")
  return 0
where
  load (graph model : String) : IO Program := do
    match F0.V11.read (← graphFile graph) model with
    | .ok p => pure p
    | .error _ => throw (.userError "the model does not load")
  scopeText : F0.Canonical.Coverage → String
    | .full => "-"
    | .projected excluded pending =>
      let path := fun (p : List String) => String.intercalate "::" p
      String.intercalate "," (excluded.map (fun (k, i) => s!"{k}@{i}") ++
        pending.map fun (i, a, b) => s!"refines@{i}:{path a}:{path b}")

/-- `slots <graph> <model> <depth> <first> <count>` writes the hints of some slices, and with
the first slice those of the initial states. -/
def writeSlots (graph model : String) (depth first count : Nat) : IO UInt32 := do
  let p ← writeTable.load graph model
  let all := build (← certificate "cert.json").states
  let seats := number 0 1 all
  let index := Std.TreeMap.ofList seats V.cmp
  let seat (w : V) : IO Nat := match index.get? w with
    | some n => pure n
    | none => throw (.userError "a successor is outside the engine's state set")
  let hint (v : V) : IO (List Nat) := match p.look v with
    | .ok (ws, none) => ws.mapM seat
    | .ok (_, some _) => throw (.userError "a state fails")
    | _ => throw (.userError "a state has a gap")
  if first == 0 then
    IO.FS.writeFile "starts.json" (toJson (← p.starts.mapM seat)).compress
  for i in List.range' first count do
    let at_ := String.ofList ((List.range depth).reverse.map fun b => if i.testBit b then '1' else '0')
    let sub := fun (s : String) => all.sub (s.toList.map fun c => if c == '0' then 0 else 1)
    let states := (number 0 1 (sub at_)).map (·.1)
    let after ← (separator at_).mapM fun mid => match sub mid with
      | .node _ v _ => hint v
      | .leaf => throw (.userError "separator")
    let hints : Hints := { count := states.length, slots := ← states.mapM hint, after }
    IO.FS.writeFile s!"slots_{at_}.json" (toJson hints).compress
  return 0

/-- `rule <graph> <model> <engine.json>` is `table`, and says which symbolic rule of v1.0.1
selects the model. -/
def writeRule (graph model engine : String) : IO UInt32 := do
  let .ok c := F0.Canonical.read (← graphFile graph) model | throw (.userError "v1.0 does not load")
  if (TupleProof.Scatter.select c).isSome then IO.println "rule\tscatter"
  else if (TupleProof.Timer.select c).isSome then IO.println "rule\ttimer"
  else throw (.userError "no symbolic rule selects the model")
  writeTable graph model engine

def main : List String → IO UInt32
  | ["table", graph, model, engine] => writeTable graph model engine
  | ["slots", graph, model, depth, first, count] =>
    writeSlots graph model depth.toNat! first.toNat! count.toNat!
  | ["rule", graph, model, engine] => writeRule graph model engine
  | _ => throw (.userError "usage: table|rule GRAPH MODEL ENGINE | slots GRAPH MODEL DEPTH FIRST COUNT")

end F0.V11.Hint
