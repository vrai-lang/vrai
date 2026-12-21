import ScalarSamples

namespace B1.V1.Tests.Calls

open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 100

def dieGraph := sourceGraph% "die_hard"
def fanGraph := sourceGraph% "fan"

-- The same rule at either pour and on either side of the helper's guard.
example : Proven dieGraph "die_hard" ⟨1,1,some 4⟩ := exercise ⟨by rfl,by decide +kernel⟩
example : Proven dieGraph "die_hard" ⟨4,2,some 4⟩ := exercise ⟨by rfl,by decide +kernel⟩
example : Proven dieGraph "die_hard" ⟨1,1,some 5⟩ := exercise ⟨by rfl,by decide +kernel⟩
example : Proven dieGraph "die_hard" ⟨4,2,some 5⟩ := exercise ⟨by rfl,by decide +kernel⟩

-- A separate three-helper program with the implementation first.
example : Proven fanGraph "fan" ⟨1,0,none⟩ := exercise ⟨by rfl,by decide +kernel⟩
example : Proven fanGraph "fan" ⟨4,1,none⟩ := exercise ⟨by rfl,by decide +kernel⟩

def originalCrossing (g : Graph) (m : String) (old : Bool) : Bool := Id.run do
  let i := strict m
  let some q := classify g i | return false
  let l := q.reading.layout
  let some h := header g i | return false
  return (Lex.resolveAll (schedule h) == some q.reading.uses) &&
    cross g i l && agrees g m l && accepts g i l == old &&
    l.delta == 1 && l.binding.generated.length == 2 && l.sites.map Site.physical == [1]

example : originalCrossing fanGraph "fan" false = true ∧
    originalCrossing dieGraph "die_hard" true = true := by decide +kernel

-- This finite differential is independent of the proof invocation above.
-- Compare complete ordered lists (including duplicates), fault and both
-- predicate slots across the full declared product, including unreachable states.
private def encode (ctx : SourceSem.Ctx) : SourceSem.Val → Option TypedTLA.Val
  | .record owner names (.cons (.int x) (.cons (.int y) .nil)) => do
    guard (owner == ctx.frame.state.name.text && names == ctx.frame.state.fields.map (·.name.text))
    return .pair (.int x) (.int y)
  | _ => none

private def axis (f : FieldDecl) : Option (List Int) := do
  let .mk (.range (.mk (.int lo) _) (.mk (.int hi) _) true) _ := f.ty | none
  guard (lo ≤ hi)
  return (List.range ((hi-lo).toNat+1)).map (fun n => lo + Int.ofNat n)

private def grid (g : Graph) (m : String) (count arity falseCount : Nat) : IO Unit := do
  let .ready ctx starts := SourceSem.load g m | throw (IO.userError s!"{m} load")
  let some c := Machine.produce g m | throw (IO.userError s!"{m} production")
  let some [xs,ys] := ctx.frame.state.fields.mapM axis | throw (IO.userError s!"{m} axes")
  let some roots := starts.mapM (encode ctx) | throw (IO.userError s!"{m} init")
  unless roots.length == 1 && decide (c.source.initial = (roots,false)) &&
      xs.length * ys.length == count do throw (IO.userError s!"{m} domain")
  let mut failed := 0
  for x in xs do
    for y in ys do
      let v := Point.mk x y none
      let .done ws fault := SourceSem.step ctx (v.source ctx)
        | throw (IO.userError s!"{m} gap at {x},{y}")
      let some vs := ws.mapM (encode ctx) | throw (IO.userError s!"{m} state shape")
      unless !fault && vs.length == arity &&
          decide (c.source.successors v.machine = (vs,fault)) do
        throw (IO.userError s!"{m} ordered transition at {x},{y}")
      let [.ok (.bool true),.ok (.bool named)] := c.source.observations v.machine
        | throw (IO.userError s!"{m} physical slots at {x},{y}")
      let expected := [SourceSem.Pred.verdict .holds,SourceSem.predOf (.ok (.bool named))]
      unless decide (SourceSem.preds ctx (v.source ctx) = expected) do
        throw (IO.userError s!"{m} predicates at {x},{y}")
      if !named then failed := failed + 1
  unless failed == falseCount do throw (IO.userError s!"{m} false slots")
  IO.println s!"{m} {count} states, {arity*count} ordered candidates, {failed} false named slots"

#eval show IO Unit from do
  for (id,n,arity,failures) in [("die_hard",24,6,4),("fan",60,1,6)] do
    let g ← load id
    let [m] := g.models | throw (IO.userError id)
    let some q := classify g (strict m) | throw (IO.userError s!"{id} admission")
    unless (Surface.Check.checkModel g m false).toOption.isSome do
      throw (IO.userError s!"{id} ordinary")
    grid g m n arity failures
    IO.println s!"{id} costs={repr q.cost} ordinary and production OK"

end B1.V1.Tests.Calls
