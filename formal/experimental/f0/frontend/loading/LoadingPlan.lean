import Integrated

namespace F0.Loading
open Surface SourceSem Frontend

/-- A resolved request, still to be proved. Keep both endpoints, the actual
mapping body, and the occurrence in the selected composed model. -/
structure Pending where
  position : Nat
  request : Refinement
  target : SpecItem
  mapping : FnItem

structure Plan where
  source : Graph
  canonical : Graph
  view : SafetyProjection
  pending : List Pending

def methodAt (items : List Item) (owner name : String) : Except String FnItem := do
  let [f] := items.flatMap (fun
    | .impl i => if i.ty.text == owner && i.traitPath.isNone && i.typeParams.isEmpty &&
        i.tyArgs.isEmpty then i.items.filter (·.name.text == name) else []
    | _ => []) | throw "missing or ambiguous method"
  unless f.typeParams.isEmpty && f.params.isEmpty && !f.isSpec do throw "method signature"
  return f

def endpoints (items : List Item) (es : List ModelEntry) : Except String String := do
  let some (e,_) := setting es "init" | throw "missing init"
  let some (o,_) := pair e | throw "init owner"
  let [_] := items.filter (fun
    | .struct s => s.name.text == o.text && s.typeParams.isEmpty
    | _ => false) | throw "state declaration"
  for k in ["init","next"] do
    let some (v,_) := setting es k | throw "missing action"
    let some (a,b) := pair v | throw "action path"
    let f ← methodAt items a.text b.text
    unless a.text == o.text && f.kind == .action && (k == "init" && f.selfParam.isNone ||
        k == "next" && f.selfParam.any (·.mode == .move)) &&
        [some o.text, some "Self"].contains (typeName? f.ret) do throw "action signature"
  return o.text

def obligation (items : List Item) (specs : List (String × SpecItem)) (owner : String)
    (pos : Nat) (r : Refinement) : Except String Pending := do
  let [s] := r.spec.segments | throw "target path"
  let [(_,target)] := specs.filter (·.2.name.text == s.text) | throw "target spec"
  let dst ← endpoints items target.entries
  let [a,b] := r.map.segments | throw "map path"
  let f ← methodAt items a.text b.text
  unless a.text == owner && f.kind == .fn && f.selfParam.any (·.mode == .move) &&
      typeName? f.ret == some dst do throw "map signature"
  return ⟨pos,r,target,f⟩

def prepare (g : Graph) (m : String) : Except String Plan := do
  let linked ← Integrated.modules g m
  let flat ← Integrated.models linked m
  let .ok (_,items) := entryItems flat | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  let es := model.entries
  let refs := es.zipIdx.filterMap fun
    | (.refines rs _,i) => some (rs,i)
    | _ => none
  if refs.isEmpty then return ⟨g,flat,← project flat m,[]⟩
  let [(rs,i)] := refs | throw "duplicate refinement setting"
  if rs.isEmpty then throw "empty refinement"
  let .ok r := Modules.resolve g m | throw "refinement link"
  let owner ← endpoints items es
  let pending ← rs.mapM (obligation items r.specs owner i)
  -- Only the remaining entries use the old validator. The view retains
  -- every refinement in its checked partition and in the model itself.
  validate items (es.filter fun | .refines .. => false | _ => true)
  return ⟨g,flat,view flat m es,pending⟩

end F0.Loading
