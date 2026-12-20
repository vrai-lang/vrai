import SpecializationDiscoveryDeclarations

/-! Expose the two actual pending queues without changing caller typing, error collection or sorting. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def callers : Check.M (List Diag) := do
  let mut errors : List Diag := []
  for u in List.range (← get).units.size do
    let items ← inUnit u fnItems
    for (owner, iface, f) in items do
      if let some e ← collect (inUnit u (defineCallable owner iface f)) then
        modify fun s => {s with within := none, inMono := false, synthetic := false}
        errors := errors ++ [e]
  return errors

theorem split_callers : defineCallables = (do
    let es ← callers
    return es ++ (← drainPending)) := by
  simp only [callers,defineCallables,bind_assoc,pure_bind]
  rfl

def before : Check.M (List Diag) := do
  declare
  return (← defineConsts) ++ (← callers)

def between (errors : List Diag) : Check.M ModelInfo := do
  if let some d ← firstError errors then throw d
  inUnit 0 (lowerModel false)

def after (info : ModelInfo) (errors : List Diag) : Check.M ModelInfo := do
  if let some d ← firstError errors then throw d
  markRecursion
  return info

def phases (drain : Check.M (List Diag)) : Check.M ModelInfo := do
  let es ← before
  let info ← between (es ++ (← drain))
  after info (← drain)

theorem production_phases : Check.run false = phases drainPending := by
  rw [split_run]
  simp only [remainder,split_callers,phases,before,between,after,bind_assoc,pure_bind,
    List.append_assoc]
  iterate 5 (apply congrArg; funext x)
  cases x <;> rfl

end Independence.Discovery
