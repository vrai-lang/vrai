import ReadBackRoute

namespace F0029.RustSearch.ReadBack
open _root_.Surface

/-- A single effect table over an atom domain, with integer columns and
    a single-integer handler. Positions and names come from the source. -/
structure Columns where
  binding : SourceSem.EffectBinding
  field : Nat
  key : String
  labels : List String
  payload : String

structure Layout extends Columns where
  frame : SourceSem.Frame
  iface : String
  handler : String

def simple : TypeExpr → Option String
  | .mk (.path ⟨[i],_⟩ []) _ => some i.text
  | _ => none

def columns (g : Graph) (i h : String) (fr : SourceSem.Frame) : Option Columns := do
  let [(iface,b)] := fr.bound | none
  guard (iface == i && b.iface.name.text == i && b.struct.name.text == h)
  let [(key,labels)] := fr.domains | none
  guard (!labels.isEmpty && decide labels.Nodup)
  let [file] := g.files | none
  let names := file.ast.items.filterMap fun
    | .type d => some d.name.text
    | .trait t => some t.name.text
    | .struct s => some s.name.text
    | _ => none
  guard (decide names.Nodup)
  guard (file.ast.items.any fun
    | .type ⟨k,[],.atoms,_⟩ => k.text == key
    | _ => false)
  let [payload] := b.struct.fields | none
  guard (simple payload.ty == some "Int" && b.struct.derived.isEmpty)
  guard (fr.state.derived.isEmpty && decide (fr.state.fields.map (·.name.text)).Nodup)
  let [(field,owner)] := SourceSem.keyedIfaces [i] fr.state | none
  guard (owner == i)
  let idx := fr.state.fields.findIdx (·.name.text == field)
  let some fd := fr.state.fields[idx]? | none
  let .mk (.path _ [kt,_]) _ := fd.ty | none
  guard (simple kt == some key)
  guard (fr.state.fields.all fun f => f.name.text == field || simple f.ty == some "Int")
  guard (SourceSem.storedInterfaces g == [i])
  return ⟨b,idx,key,labels,payload.name.text⟩

/-- si05 checks operation signatures, consumption, live instances, placement
    and key provenance, including commitment, before returning the frame. -/
def source (g : Graph) (m : String) : Option Layout := do
  let some (.keyed i h) := route g m | none
  let .ok fr := SourceSem.readFrame g m | none
  return ⟨← columns g i h fr,fr,i,h⟩

theorem source_checked (ok : source g m = some l) :
    route g m = some (.keyed l.iface l.handler) ∧
    SourceSem.readFrame g m = .ok l.frame ∧
    columns g l.iface l.handler l.frame = some l.toColumns := by
  unfold source at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  obtain ⟨c,hc,he⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj he
  exact ⟨by assumption, by assumption, hc⟩

end F0029.RustSearch.ReadBack
