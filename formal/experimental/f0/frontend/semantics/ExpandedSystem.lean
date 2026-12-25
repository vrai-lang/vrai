import ExpandedMatch

namespace ExpandedSystem
open Surface SourceSem

-- Reuse the original type walker on both sides of a top-level map.
-- A key bound alone creates slot 0. Do not short circuit an unread value.
def marked (fr : Frame) (t : TypeExpr) : Res Bool := do
  if let .mk (.path ⟨[m],_⟩ [k,v]) _ := t then
    if m.text == "Map" then
      let key ← typeBound fr (bodyDepth-1) k
      let value ← typeBound fr (bodyDepth-1) v
      return key || value
  typeBound fr bodyDepth t

def generated (fr : Frame) (v : Val) : Res (Option Pred) := do
  let fs := fr.state.fields
  let marks ← mapM' (fun (d : FieldDecl) => marked fr d.ty) fs
  if !marks.any id then return none
  let .record _ ns vs := v | .gap (.frame "state value")
  let rows ← mapM' (fun ((d : FieldDecl), b) => do
    if !b then return true
    let some w := field d.name.text ns vs.toList | .gap (.name d.name.text)
    withinType fr d.ty w) (fs.zip marks)
  return some (.verdict (if rows.all id then .holds else .fails))

-- Retain the frozen evaluator's step, invariant list and priority.
def priority (c : Ctx) (result : Run) (ps : List Pred) : Res (Option Failure) :=
  match result with
  | .gap g => .gap g
  | .done ws fault =>
    match ps.find? isGap with
    | some (.gap g) => .gap g
    | _ =>
      if fault then .ok (some .stepFault) else
      match firstIndex (· == .verdict .faults) 0 ps with
      | some i => .ok (some (.predicateFault i))
      | none =>
        match firstIndex (· == .verdict .fails) 0 ps with
        | some i => .ok (some (.predicateFalse i))
        | none =>
          if c.frame.deadlock.enabled ∧ ws = [] then .ok (some .deadlock) else .ok none

def diagnose (c : Ctx) (v : Val) : Res (Option Failure) :=
  let first := match generated c.frame v with
    | .ok p => p.toList
    | .fault => [.verdict .faults]
    | .gap g => [.gap g]
  let ps := first ++ c.frame.requests.map fun (_,f) =>
    predOf (evalBlock budget c ⟨[],some v,[]⟩ f.body)
  priority c (step c v) ps

theorem compatible {c : Ctx} {v : Val}
    (h : generated c.frame v = SourceSem.generated c.frame v) :
    diagnose c v = SourceSem.diagnose c v := by
  unfold diagnose priority SourceSem.diagnose preds
  rw [h]
  cases step c v <;> rfl

end ExpandedSystem
