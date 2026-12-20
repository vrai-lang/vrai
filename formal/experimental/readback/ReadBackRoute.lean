import RustSearchLinks
import SemFrame

/- A proof plan is selected from the original input, before inspecting any
   answer or running any proof. This module has no issuance authority. -/
namespace F0029.RustSearch.ReadBack
open _root_.Surface

inductive Route where
  | plain
  | keyed (iface handler : String)
  deriving Repr, DecidableEq

/-- One entry unit, one selected model. Count even malformed type entries.
    A failed keyed check must never trigger a retry through the plain gate. -/
def route (g : Graph) (name : String) : Option Route := do
  let [file] := g.files | none
  guard (file.path == g.entry)
  let items := file.ast.items
  let .ok m := SourceSem.selectModel name items | none
  let traits := items.filterMap fun | .trait t => some t | _ => none
  let entries := m.entries.filter fun | .type .. => true | _ => false
  match traits, entries with
  | [], [] => return .plain
  | [t], [binding] =>
    let some (i,h) := binding.handler? | none
    guard (t.keyword == .effect && t.name.text == i.text)
    let structs := items.filterMap fun
      | .struct s => if s.name.text == h.text then some s else none
      | _ => none
    let [s] := structs | none
    let impls := items.filterMap fun
      | .impl d => if d.ty.text == s.name.text &&
          d.traitPath.map (·.segments.map (·.text)) == some [i.text] then some d else none
      | _ => none
    let [_] := impls | none
    return .keyed i.text h.text
  | _, _ => none

theorem deterministic (a : route g m = some i) (b : route g m = some j) : i = j :=
  Option.some.inj (a.symm.trans b)

theorem exclusive (a : route g m = some (.keyed i h)) : route g m ≠ some .plain := by
  intro b
  cases deterministic a b

end F0029.RustSearch.ReadBack
