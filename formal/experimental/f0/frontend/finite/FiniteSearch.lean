import FiniteCheck
import SemQuote

namespace Frontend.Finite
open SourceSem

deriving instance Lean.ToExpr for Val, Vals
deriving instance Lean.ToExpr for Failure
deriving instance Lean.ToExpr for Witness
deriving instance Repr for Val, Vals
deriving instance Lean.ToJson for Failure
instance : Lean.ToJson Val := ⟨fun v => .str (reprStr v)⟩
deriving instance Lean.ToJson for Witness

def describe : Gap → String
  | .frame s => "frame " ++ s
  | .name s => "name " ++ s
  | .construct s span => s!"{s} at {span.lo}..{span.hi}"
  | .fuel => "fuel"

-- Evaluated by the elaborator. Only the literal witness crosses into replay.
def propose (g : Surface.Graph) (m : String) (fuel : Nat) : Except String Witness := do
  let p ← Integrated.read g m
  let .ready c _ := load p.graph m | throw "load drift"
  let tr := findTrace p.graph m fuel
  if let v :: _ := tr then
    match diagnose c v with
    | .ok (some f) => return ⟨exclusions p, tr, some f⟩
    | .gap .fuel => throw "limit: evaluator fuel"
    | .gap gap => throw ("unsupported: " ++ describe gap)
    | _ => throw "diagnostic drift"
  let states := (reach p.graph m fuel).eraseDups
  if states.length > fuel then throw "limit: state count"
  unless checkSafe p.graph m states do throw "limit: incomplete exploration"
  return ⟨exclusions p, states, none⟩

def input : IO Surface.Graph := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "graph.json") >>= Surface.decodeGraph)

elab "finiteGraph%" : term => do return Lean.toExpr (← input)
elab "candidate% " model:str fuel:num : term => do
  match propose (← input) model.getString fuel.getNat with
  | .error reason => throwError "search refused: {reason}"
  | .ok w =>
    IO.FS.writeFile "candidate.json" (Lean.toJson w).compress
    return Lean.toExpr w

end Frontend.Finite
