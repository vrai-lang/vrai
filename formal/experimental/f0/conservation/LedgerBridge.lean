import LedgerInput

namespace Ledger
open SourceSem

def emit (c : Ctx) (site : Surface.Span) (x y : Res Val) : Run :=
  Run.ofRes do
    let st := c.frame.state
    let written ← mapM' id [do pure ("free", ← x), do pure ("held", ← y)]
    let vs ← assemble c st.fields written none site
    pure (.record st.name.text (st.fields.map (·.name.text)) (.ofList vs))

def Arm.run (a : Arm) (c : Ctx) (s : Counts) (balance : Int) : Run :=
  match boolOf (.ok (.bool (decide (balance > 0)))) with
  | .ok true => emit c a.site (checked (a.update s).free) (checked (a.update s).held)
  | .ok false => .done [] false
  | .fault => .done [] true
  | .gap g => .gap g

def Program.run (p : Program) (c : Ctx) (s : Counts) : Run :=
  Run.concat [Run.concat [p.reserve.run c s s.free, p.cancel.run c s s.held]]

def Program.slots (p : Program) (s : Counts) : List Pred :=
  [predOf (do
     let v ← add s.free s.held
     pure (.bool (decide (v = Val.int p.total)))),
   predOf (.ok (.bool (decide (s.held ≤ p.limit))))]

def Arm.stores (a : Arm) (c : Ctx) :=
  ∀ s : Counts, emit c a.site (.ok (.int s.free)) (.ok (.int s.held)) = .done [row s] false

structure Corresponds (c : Ctx) (starts : List Val) (p : Program) : Prop where
  initial : starts = [row p.start]
  deadlock : c.frame.deadlock.enabled = false
  actions : ∀ s, step c (row s) = p.run c s
  slots : ∀ s, preds c (row s) = p.slots s
  reserve : p.reserve.stores c
  cancel : p.cancel.stores c

macro "ledger_bridge" : tactic =>
  `(tactic| exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)

end Ledger
