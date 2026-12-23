import TupleBatch

namespace TupleProof.Timer
open SourceSem F0.Canonical

structure Layout where
  owner : String
  dial : String
  clock : String
  age : String
  last : Int
  horizon : Nat
  threshold : Int
  cap : Int
  span : Surface.Span

def Layout.times (l : Layout) := (List.range (l.horizon+1)).map Int.ofNat
def Layout.row (l : Layout) (h t a : Int) :=
  Val.record l.owner [l.dial,l.clock,l.age] (.cons (.int h) (.cons (.int t) (.cons (.int a) .nil)))

def proposeLayout (c : Context) : Option Layout := do
  let [(_, .int rho),(_, .int n),(_, .int unit)] := c.ctx.consts | none
  let .record owner [x,y,z] (.cons (.int h) (.cons (.int _) (.cons (.int _) .nil))) ← c.starts.getLast? | none
  guard (c.ctx.frame.requests.isEmpty && n ≥ 0)
  let some span := c.ctx.frame.methods.findSome? (fun f => match (blockParts f.body).2 with
    | .mk (.struct _ _ _ (some _)) s => some s | _ => none) | none
  return ⟨owner,x,y,z,h,n.toNat,unit-rho,unit+rho,span⟩

def gate (b : Res Val) (r : Run) : Run :=
  match boolOf b with
  | .ok true => r
  | .ok false => .done [] false
  | .fault => .done [] true
  | .gap g => .gap g

def inc (l : Layout) (h : Int) : Res Val := do
  if ← boolOf (.ok (.bool (decide (Val.int h ≠ Val.int l.last)))) then add h 1 else pure (.int 1)

def reset (l : Layout) (c : Ctx) (h t a : Int) : Run :=
  gate (.ok (.bool (decide (a ≥ l.threshold)))) (Run.ofRes (do
    let ws ← mapM' id [(do pure (l.dial, ← (do narrowV c .int (← inc l h)))),.ok (l.age,.int 0)]
    let vs ← assemble c c.frame.state.fields ws (some (l.row h t a)) l.span
    pure (.record l.owner [l.dial,l.clock,l.age] (.ofList vs))))

def delta (t a j : Int) : Res Val := do
  let d ← intOf (← sub j t)
  add a d

def advance (l : Layout) (c : Ctx) (h t a j : Int) : Run :=
  gate (.ok (.bool (decide (j ≥ t)))) (
    match delta t a j >>= fun v => pure v with
    | .ok v => gate (do pure (.bool (decide ((← intOf v) ≤ l.cap))))
        (Run.ofRes (do
          let vs ← mapM' id [.ok (.int h),.ok (.int j),narrowV c .int v]
          pure (.record l.owner [l.dial,l.clock,l.age] (.ofList vs))))
    | .fault => .done [] true
    | .gap g => .gap g)

def batch (l : Layout) (c : Ctx) (h t a : Int) :=
  Run.concat [Run.concat [reset l c h t a, Run.concat (l.times.map (advance l c h t a))]]

def bounds (l : Layout) (h t : Int) : List Pred :=
  [.verdict (if [decide (1 ≤ h) && decide (h ≤ l.last),decide (0 ≤ t) && decide (t ≤ l.horizon),true].all id
    then .holds else .fails)]

structure Bridge (l : Layout) (c : Context) : Prop where
  start : c.starts = (List.range l.last.toNat).flatMap fun i => l.times.map fun t => l.row (Int.ofNat i+1) t 0
  actions : ∀ h t a, step c.ctx (l.row h t a) = batch l c.ctx h t a
  marks : ∀ h t a, preds c.ctx (l.row h t a) = bounds l h t
  write : ∀ h t a k, assemble c.ctx c.ctx.frame.state.fields [(l.dial,.int k),(l.age,.int 0)]
    (some (l.row h t a)) l.span = .ok [.int k,.int t,.int 0]
  limits : 1 ≤ l.last ∧ l.last ≤ maxI64 ∧ 0 ≤ l.cap ∧ (l.horizon : Int) + l.cap ≤ maxI64

end TupleProof.Timer
