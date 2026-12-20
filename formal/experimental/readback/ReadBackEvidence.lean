import ReadBackProjection

namespace F0029.RustSearch.ReadBack.Keyed
open _root_.Surface

/-- Specialized, single-payload representation for the typed F0029
    checker. Binding and nominal origin remain on the source side. -/
def project (g : Graph) (m : String) (l : Layout) : Option Graph := do
  let [file] := g.files | none
  let items := file.ast.items
  let .ok model := SourceSem.selectModel m items | none
  let atom@(.atoms key _ _) :: binding@(.type ..) :: settings := model.entries | none
  let some (i,h) := binding.handler? | none
  guard (i.text == l.iface && h.text == l.handler && key.text == l.key &&
    model.base.isNone && l.binding.ops.length == 3)
  let [decl] := items.filterMap (fun | .type d => some d | _ => none) | none
  let s := l.frame.state
  let [impl] := items.filterMap (fun
    | .impl t => if t.ty.text == s.name.text && t.traitPath.isNone then some t else none
    | _ => none) | none
  let col ← s.fields[l.field]?
  let [data] := l.binding.struct.fields | none
  let .mk (.path path [domain,_]) span := col.ty | none
  let fields := s.fields.set l.field {col with ty := .mk (.path path [domain,data.ty]) span}
  let init := l.frame.init.name.text
  let next := l.frame.next.name.text
  let [actor] := impl.items.filter fun f =>
    f.kind == .action && f.name.text != init && f.name.text != next | none
  let fs ← impl.items.mapM fun f => do
    if f.name.text == init then startAction l col.name.text f
    else if f.name.text == actor.name.text then worker l col.name.text f
    else some f
  let inner := {model with entries := atom :: settings}
  let ast : File := ⟨[.type decl,.struct {s with fields},.impl {impl with items := fs},.model inner]⟩
  return {g with files := [{file with ast}], models := [m], lowered := []}

/-- All three stages are indexed. A successful projection alone cannot
    supply a derivation. No packet or translated core is an input here. -/
structure Evidence (g : Graph) (m : String) where
  layout : Layout
  selected : source g m = some layout
  normalized : Graph
  projected : project g m layout = some normalized
  core : Machine.Checked normalized m
  typed : Machine.produce normalized m = some core
  ready : Finite.ready core = true

def produce (g : Graph) (m : String) : Option (Evidence g m) := do
  let ⟨l,hl⟩ ← (source g m).attach
  let ⟨n,hn⟩ ← (project g m l).attach
  let ⟨c,hc⟩ ← (Machine.produce n m).attach
  if hr : Finite.ready c then
    some ⟨l,hl,n,hn,c,hc,hr⟩
  else none

theorem Evidence.complete {g m} (d : Evidence g m) : produce g m = some d := by
  obtain ⟨l,hl,n,hn,c,hc,hr⟩ := d
  simp [produce,hl,hn,hc,hr,Option.attach]

end F0029.RustSearch.ReadBack.Keyed
