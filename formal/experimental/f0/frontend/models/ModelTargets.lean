import ModelCompose
import SemQuote

namespace F0.Models.Targets
open SourceSem
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

elab "model_graph% " file:str : term => do quoteGraph (← IO.FS.readFile file.getString)
def ledger : Surface.Graph := model_graph% "stock_ledger.json"
def museum : Surface.Graph := model_graph% "museum_capacity.json"
def history : Surface.Graph := model_graph% "history_idioms.json"

private def checks (g : Surface.Graph) (flag : String) (expected : List (Bool × Nat)) : Bool :=
  g.models.length == expected.length && (g.models.zip expected).all fun (name, b, count) =>
    match resolve g name with
    | .error _ => false
    | .ok r =>
      match Ident.lookup flag r.ctx.consts with
      | some (.bool v) => v == b && r.ctx.frame.requests.length == count
      | _ => false

#time theorem stock : checks ledger "RETURN_UNIT" [(true, 2), (false, 2)] = true := by
  decide +kernel
#time theorem capacity : checks museum "CHECK_CAPACITY" [(true, 1), (false, 1)] = true := by
  decide +kernel
#time theorem idioms :
    checks history "GHOST" ([(true, 4), (false, 0), (true, 1)] ++
      (List.replicate 4 [(false, 0), (true, 1), (true, 0)]).flatten) = true := by
  decide +kernel

private def explicitClears : Bool := Id.run do
  let .ok c := compose history "clean_native" | return false
  return ["invariants", "step_properties"].all fun k =>
    match c.slots.find? (fun s => key s.entry == .setting k) with
    | some ⟨.model "clean_native" .., .set _ (.mk (.seq []) _) _⟩ => true
    | _ => false

theorem emptyLists : explicitClears = true := by decide +kernel
end F0.Models.Targets
