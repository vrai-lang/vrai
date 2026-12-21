import SpockIR.Eval
import SpockIR.Json

/-! Research probe for docs/research/nested-call-ordering (#608). For each exported IR
program, list the ordered outcomes of `init` and of `next` at every state reached from them
(`SpockIR.outs` of the action's program: each yield and each fault, in the order the
evaluator reads them), with the model's invariants and constraints at each reached state.
`collected` is `runAction`'s answer at the same state, the value `Ctx.successors` gives and
`spockir walks` reports. `lean_compare.py` replays the search over these rows.

Only `S { n: Int }` states. The reached states are explored breadth first, in the order they
are yielded, up to `bound` of them; a replay that needs a state past it fails.

Not a target of the package and not imported by `SpockIR`: run it with
`lake env lean --run NestedEvents.lean INPUTS` after `lake build SpockIR`. -/

open Lean (Json toJson)

namespace NestedEvents

abbrev Result := Except String

def bound : Nat := 16

def errJson (e : SpockIR.Err) : Json :=
  Json.mkObj [("kind", Json.str e.kind), ("msg", Json.str e.msg)]

def intState : SpockIR.Val → Result Int
  | .struct _ [.int n] => pure n
  | _ => throw "expected IR record S { n: Int }"

def state (c : SpockIR.Ctx) (n : Int) : SpockIR.Val := .struct c.prog.state [.int n]

/-- The ordered outcomes of `act(args)`, the yielded states among them, and the collected
answer. -/
def observe (c : SpockIR.Ctx) (act : SpockIR.ActionId) (args : List SpockIR.Val) :
    Result (Json × List Int) := do
  let events ← (SpockIR.outs (SpockIR.actionProg c SpockIR.maxDepth act args)).mapM fun
    | some (.ok () v) => return Sum.inl (← intState v)
    | some (.err e _) => return Sum.inr e
    | none => throw "incomplete enumeration"
  let yields := events.filterMap fun | .inl n => some n | .inr _ => none
  let collected ← match SpockIR.runAction c SpockIR.maxDepth act args with
    | .error e => pure (errJson e)
    | .ok vs => toJson <$> vs.mapM intState
  let json := events.map fun | .inl n => toJson n | .inr e => errJson e
  return (Json.mkObj [("events", Json.arr json.toArray), ("collected", collected)], yields)

def predicates (c : SpockIR.Ctx) (fs : List SpockIR.FnId) (n : Int) : Json :=
  Json.arr (fs.map fun f => match c.predicate f (state c n) with
    | .ok b => toJson b
    | .error e => errJson e).toArray

def probe (c : SpockIR.Ctx) : Result Json := do
  let m := c.prog.model
  let (init, first) ← observe c m.init []
  let mut seen : List Int := []
  let mut queue := first
  let mut rows : Array Json := #[]
  while !queue.isEmpty && rows.size < bound do
    let n :: rest := queue | break
    queue := rest
    if seen.contains n then continue
    seen := seen ++ [n]
    let (step, ys) ← observe c m.next [state c n]
    queue := queue ++ ys
    rows := rows.push (Json.mkObj [("n", toJson n),
      ("invariants", predicates c m.invariants n),
      ("constraints", predicates c m.constraints n), ("step", step)])
  return Json.mkObj [("init", init), ("rows", Json.arr rows),
    ("truncated", toJson (queue.any fun n => !seen.contains n))]

def readCase (j : Json) : Result Json := do
  let name ← j.getObjValAs? String "name"
  let p ← SpockIR.decodeProgram (← j.getObjVal? "ir")
  let body ← match SpockIR.Ctx.load p with
    | .error e => pure (Json.mkObj [("load", errJson e)])
    | .ok c => probe c
  return Json.mkObj [("name", Json.str name), ("lean", body)]

end NestedEvents

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "usage: NestedEvents.lean INPUTS.jsonl")
  for line in (← IO.FS.lines input) do
    match Json.parse line >>= NestedEvents.readCase with
    | .ok j => IO.println j.compress
    | .error e => throw (IO.userError e)
