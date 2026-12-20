import ScopeInventory

/- Source syntax only. This module extends the finite catalog in a separate
   research build. The ordinary checker, independent handle discipline,
   F0029 producer and IR comparison each retain their own premises. -/
namespace Scope.Keyed
open Surface

structure Shape where
  iface : String
  owners : List String
  ctor : String
  put : String
  read : String
  start : String
  worker : String

private def named (n : String) : TypeExpr → Bool
  | .mk (.path ⟨[x],_⟩ []) _ => x.text == n
  | _ => false

private def pair (n : String) : TypeExpr → Bool
  | .mk (.tuple [a,b]) _ => named n a && named "Int" b
  | _ => false

private def inputs : List Param → Bool
  | [.mk _ t _] => named "Int" t
  | _ => false

private def methods (i : TraitItem) : Option (String × String × String) := do
  let [a,b,c] := i.items | none
  guard (i.keyword == .effect && i.typeParams.isEmpty && i.laws.isEmpty &&
    i.items.all (fun f => f.kind == .action && !f.isSpec) &&
    decide (i.items.map (·.name.text)).Nodup &&
    a.selfParam.isNone && a.params.isEmpty && named "Self" a.ret &&
    b.selfParam.map (·.mode) == some .move && inputs b.params && named "Self" b.ret &&
    c.selfParam.map (·.mode) == some .move && c.params.isEmpty && pair "Self" c.ret)
  return (a.name.text,b.name.text,c.name.text)

private def handler (s : Shape) (selected : String) (d : StructItem) (i : ImplItem) : Option Unit := do
  let h := d.name.text
  let [col] := d.fields | none
  let [a,b,c] := i.items | none
  let scalar := named "Int" col.ty
  let history := match col.ty with
    | .mk (.path ⟨[x],_⟩ [t]) _ => h != selected && x.text == "Seq" && named "Int" t
    | _ => false
  guard ((scalar || history) && i.traitPath.map (·.segments.map (·.text)) == some [s.iface] &&
    i.items.map (·.name.text) == [s.ctor,s.put,s.read] &&
    i.items.all (fun f => f.kind == .action) &&
    a.selfParam.isNone && a.params.isEmpty && named h a.ret &&
    b.selfParam.map (·.mode) == some .move && inputs b.params && named h b.ret &&
    c.selfParam.map (·.mode) == some .move && c.params.isEmpty && pair h c.ret)
  if scalar then
    let .mk [] (.mk (.struct ⟨[n],_⟩ [] [(fd,some (.mk (.int _) _))] none) _) _ := a.body | none
    let .mk [] (.mk (.struct ⟨[p],_⟩ [] [(wd,some _)] none) _) _ := b.body | none
    let .mk [] (.mk (.tuple [.mk .selfValue _,_]) _) _ := c.body | none
    guard (n.text == h && p.text == h && fd.text == col.name.text && wd.text == col.name.text)

private def table (key iface : String) : TypeExpr → Bool
  | .mk (.path ⟨[x],_⟩ [t,.mk (.anyTrait ⟨[i],_⟩ []) _]) _ =>
    x.text == "Map" && named key t && i.text == iface
  | _ => false

private def state (s : Shape) (key : String) (d : StructItem) (i : ImplItem) : Option Unit := do
  let [col] := d.fields.filter (fun f => !named "Int" f.ty) | none
  guard (table key s.iface col.ty && i.traitPath.isNone)
  let [start,worker,step,pred] := i.items | none
  guard (i.items.map (·.kind) == [.action,.action,.action,.fn] &&
    step.selfParam.isSome && pred.selfParam.isSome)
  let .mk [.let_ _ none (.mk (.call (.mk (.path ⟨[iface,ctor],_⟩) _) []) _) _] _ _ :=
    start.body | none
  let .mk [.require ..,.let_ _ none _ _,.let_ _ none
    (.mk (.method (.mk (.index _ _) _) put [_]) _) _,
    .let_ (.mk (.tuple [_,_]) _) none (.mk (.method _ read []) _) _] _ _ := worker.body | none
  guard (iface.text == s.iface && ctor.text == s.ctor && put.text == s.put && read.text == s.read)

def shape (items : List Item) (m : ModelItem) : Option Shape := do
  let [.atoms k _ _,handle,.set a _ _,.set b _ _,.set c (.mk (.seq [_]) _) _,
    .set d (.mk (.bool false) _) _] := m.entries | none
  guard ([a,b,c,d].map (·.text) == ["init","next","invariants","deadlock"])
  let (x,h) ← handle.handler?
  let .type ⟨key,[],.atoms,_⟩ :: .trait iface :: rest := items | none
  let (ctor,put,read) ← methods iface
  guard (x.text == iface.name.text && key.text == k.text)
  let structs := rest.filterMap fun | .struct t => some t | _ => none
  let impls := rest.filterMap fun | .impl t => some t | _ => none
  let names := structs.map (·.name.text)
  let owner ← stateName m
  guard (names == impls.map (·.ty.text) && decide (key.text :: x.text :: names).Nodup &&
    names.getLast? == some owner && names.dropLast.contains h.text &&
    (rest.map fun | .struct _ => 0 | .impl _ => 1 | .model _ => 2 | _ => 3) ==
      (names.flatMap fun _ => [0,1]) ++ List.replicate (rest.length - 2 * names.length) 2)
  let impl ← impls.getLast?
  let [start,worker,_,_] := impl.items | none
  guard (decide [start.name.text,worker.name.text,ctor,put,read].Nodup)
  let s : Shape := ⟨x.text,names.dropLast,ctor,put,read,start.name.text,worker.name.text⟩
  for t in structs, i in impls do
    guard (t.typeParams.isEmpty && t.derived.isEmpty && i.typeParams.isEmpty &&
      i.tyArgs.isEmpty && i.bounds.isEmpty && i.traitArgs.isEmpty)
    if t.name.text == owner then state s key.text t i else handler s h.text t i
  return s

/-- Additional forms at ordinary visited sites. Cuts, member tests,
    literals and subexpressions still use the original catalog. -/
def extra (s : Shape) (member : String) : Node → Bool
  | .ty t@(.mk (.tuple _) _) => member == s.read && s.owners.any (pair · t)
  | .ty (.mk (.anyTrait ⟨[x],_⟩ []) _) => x.text == s.iface
  | .expr (.mk (.tuple [.mk .selfValue _,_]) _) => member == s.read
  | .expr (.mk (.call (.mk (.path ⟨[x,y],_⟩) _) []) _) =>
    member == s.start && x.text == s.iface && y.text == s.ctor
  | .expr (.mk (.method (.mk (.index _ _) _) op [_]) _) => member == s.worker && op.text == s.put
  | .expr (.mk (.method (.mk (.path ⟨[_],_⟩) _) op []) _) => member == s.worker && op.text == s.read
  | .stmt (.let_ (.mk (.tuple [.mk (.path ⟨[_],_⟩) _,.mk (.path ⟨[_],_⟩) _]) _) none
      (.mk (.method _ op []) _) _) => member == s.worker && op.text == s.read
  | .expr (.mk (.seq []) _) => member == s.ctor
  | .expr (.mk (.seq [.mk (.path ⟨[_],_⟩) _]) _) => member == s.put
  | .expr (.mk (.binary .concat (.mk (.field (.mk .selfValue _) _) _) (.mk (.seq [_]) _)) _) => member == s.put
  | _ => false

end Scope.Keyed
