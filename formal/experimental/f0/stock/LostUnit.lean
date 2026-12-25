import StockInput
import InheritedFrame

namespace Stock.LostUnit
open SourceSem Surface Ledger InheritedFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- SemCheck expects the final state first. The trace and failure are supplied
-- independently of any model expectation.
def trace := [row ⟨1,0⟩, row ⟨1,1⟩, row ⟨2,0⟩]
def failure : Failure := .predicateFalse 0

theorem source_gap : load original "lost_unit" = .gap (.frame "model base") := by rfl

-- Pin the loaded request names, override, start and both complete step results.
def observed (g : Graph) : Bool :=
  match project g "lost_unit" with
  | .error _ => false
  | .ok op =>
    match load op "lost_unit" with
    | .ready c starts => decide (
        c.frame.consts.map (fun (name,i,_) => (name,i)) = [("STOCK",0),("RETURN_UNIT",1)] ∧
        c.frame.requests.map (·.2.name.text) = ["conservation","within_stock"] ∧
        c.consts.lookup "RETURN_UNIT" = some (.bool false) ∧
        c.consts.lookup "STOCK" = some (.int 2) ∧
        starts = [row ⟨2,0⟩] ∧
        step c (row ⟨2,0⟩) = .done [row ⟨1,1⟩] false ∧
        step c (row ⟨1,1⟩) = .done [row ⟨0,2⟩,row ⟨1,0⟩] false ∧
        preds c (row ⟨1,0⟩) = [.verdict .fails,.verdict .holds])
    | _ => false

theorem source_steps : observed original = true := by decide +kernel

#time theorem lost_unit : ViewViolation original "lost_unit" trace failure :=
  replay_sound (by rfl)

def changeModels (f : ModelItem → ModelItem) : Graph :=
  {original with files := original.files.map fun file =>
    {file with ast := {items := file.ast.items.map fun
      | .model x => .model (f x)
      | item => item}}}

def childEntries (f : List ModelEntry → List ModelEntry) : Graph :=
  changeModels fun x => if x.name.text == "lost_unit" then
    {x with entries := f x.entries} else x

def withExpectation (v : Option Expr) : Graph :=
  childEntries fun es => es.flatMap fun
    | e@(.set k _ s) => if k.text == "expect" then
        v.toList.map fun value => .set k value s else [e]
    | e => [e]

-- No assumption on the replacement expression, including its type or value.
theorem independent (v : Option Expr) :
    project (withExpectation v) "lost_unit" = project original "lost_unit" := by
  cases v <;> rfl

theorem replay_independent (v : Option Expr) :
    ViewViolation (withExpectation v) "lost_unit" trace failure := by
  obtain ⟨op,h,bad⟩ := lost_unit
  exact ⟨op,(independent v).trans h,bad⟩

end Stock.LostUnit
