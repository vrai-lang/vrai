import SymHint
import SymKeys

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

namespace SourceKeys

def arms : Act → List Act
  | .arms as => as
  | a => [a]

/-- Follow the next action's integer choice to a guarded action, either
inline or called with the current state and the fresh process id. -/
def attempt (p : Prog) (start : V) (choice : Act) : Option (List V × Act × Keys.Record) := do
  let .any (.lit (.list ids)) body := choice | none
  let c : Cube := ⟨[.fin ids], []⟩
  let env := [Sv.cell 0, .val start]
  (arms body).findSome? fun call => do
    let a ← match call with
      | .call f [.var 1, .var 0] => nth p.acts f
      | _ => some call
    let .require guard (.ret e) := a | none
    let .need _ := sev p c (budget - 1) env guard | none
    let .need _ := sev p c (budget - 2) env e | none
    let r ← Keys.step p c (budget - 3) env a
    some (ids, a, r)

def check (dump file model : String) : IO Unit := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let ctx ← stubOf g model
  let p := ctx.base.prog
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, start) ← firstStart ctx init false
  let some next := nth p.acts ctx.base.next | throw (.userError "no next")
  let some (ids, a, r) := (arms next).findSome? (attempt p start)
    | throw (.userError s!"{file}::{model} did not close an open-key guard and return")
  let some i := ids.head? | throw (.userError "no first id")
  let some j := ids.getLast? | throw (.userError "no last id")
  let atId := fun id => r.inst fun _ => id
  if (atId i).same (atId j) then throw (.userError s!"{file} ignored the key")
  -- Differential controls only. The symbolic step above runs just once.
  for id in [i, j] do
    let .done [v] false := run p budget [id, start] a
      | throw (.userError s!"{file} canonical step failed")
    unless v.same (atId id) do throw (.userError s!"{file} wrote the wrong slot")
  IO.println s!"{file}::{model} one guarded return for {ids.length} ids, both endpoint checks passed"

end SourceKeys

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  SourceKeys.check dump "barrier" "six"
  SourceKeys.check dump "simple" "five"
  SourceKeys.check dump "simple_regular" "eight"
  SourceKeys.check dump "increment_racy" "two_threads"
  SourceKeys.check dump "increment_abstract" "two_threads"
