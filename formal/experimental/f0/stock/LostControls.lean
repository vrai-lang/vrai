import LostUnit
import StockDiagnostic

namespace Stock.LostUnit
open SourceSem Surface Ledger InheritedFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def rebase (model target : String) : Graph :=
  changeModels fun x => if x.name.text == model then
    {x with base := some ⟨target,x.span⟩} else x

private def refuse (g : Graph) (why : Refusal) : Bool :=
  match replay g "lost_unit" trace failure with
  | .error r => decide (r = why)
  | .ok _ => false

theorem inheritance_controls :
    refuse (rebase "lost_unit" "missing") .missing ∧
    refuse (rebase "lost_unit" "lost_unit") .cycle ∧
    refuse (rebase "conserved" "lost_unit") .cycle ∧
    refuse (rebase "conserved" "other") .deeper ∧
    refuse (changeModels fun x => {x with base := none}) .noBase ∧
    refuse (changeModels fun x => {x with name := {x.name with text := "lost_unit"}})
      .ambiguous := by decide +kernel

private def alter (f : Ident → Expr → Span → List ModelEntry) : Graph :=
  childEntries fun es => es.flatMap fun
    | .const n v s => f n v s
    | e => [e]

private def duplicateSetting (name : String) : Graph :=
  changeModels fun x => {x with entries := x.entries.flatMap fun
    | e@(.set k ..) => if k.text == name then [e,e] else [e]
    | e => [e]}

theorem override_controls :
    refuse (alter fun n v s => [.const {n with text := "UNKNOWN"} v s]) .unknownConstant ∧
    refuse (alter fun n _ s => [.const n (.mk (.int 1) s) s]) .badLiteral ∧
    refuse (alter fun n v s => [.const n v s, .const n v s]) .duplicate ∧
    refuse (alter fun n v s => [.set n v s]) .unsupported ∧
    refuse (alter fun n _ s => [.const {n with text := "STOCK"} (.mk (.int (-1)) s) s])
      (.stop (.assumptionFalse 0)) ∧
    refuse (duplicateSetting "expect") .duplicate ∧
    refuse (duplicateSetting "inductive") (.metadata .repeatedKey) := by decide +kernel

-- Supply a real override with the parent's true literal, including its span,
-- so equality of loaded contexts checks the complete inherited frame.
private def repaired : Graph := alter fun n _ s =>
  match InductiveFrame.selected original "conserved" with
  | none => []
  | some parent => parent.entries.filterMap fun
    | .const k v _ => if k.text == n.text then some (.const n v s) else none
    | _ => none

private def restored : Graph :=
  (project repaired "lost_unit").toOption.get (by decide +kernel)

theorem repaired_safe :
    (repaired.files.any fun file => file.ast.items.any fun
      | .model child => child.name.text == "lost_unit" && child.entries.any fun
        | .const n (.mk (.bool true) _) _ => n.text == "RETURN_UNIT"
        | _ => false
      | _ => false) = true ∧
    project repaired "lost_unit" = .ok restored ∧
    replay repaired "lost_unit" trace failure = .ok false ∧
    Safe restored "lost_unit" := by
  refine ⟨rfl,rfl,rfl,?_⟩
  obtain ⟨a,h,safe⟩ := Stock.view_safe
  have same := Except.ok.inj (h.symm.trans ((input original).get isolated).accepted)
  subst a
  exact safe

theorem witness_controls :
    replay original "lost_unit" [row ⟨1,0⟩,row ⟨2,0⟩] failure = .ok false ∧
    replay original "lost_unit" trace (.predicateFalse 1) = .ok false := by
  exact ⟨rfl,rfl⟩

end Stock.LostUnit
