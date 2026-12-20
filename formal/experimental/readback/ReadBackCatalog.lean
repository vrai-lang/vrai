import ReadBackEvidence
import ReadBackBoundary

namespace F0029.RustSearch.ReadBack.Keyed
open _root_.Surface CertifiedRun

/-- The ordinary packet drops these IR declaration spans. Read them
    alongside the packet from the same capture for this experiment. -/
structure ExtraSites where
  model : Site
  types : List (Site × List Site)
  actions : List (List Site)
  fns : List (List Site)

def siteOf (s : Span) : Site := ⟨0,s.lo,s.hi⟩

private def checkImpl (iface : TraitItem) (state : String) (i : ImplItem) : Bool :=
  i.typeParams.isEmpty && i.bounds.isEmpty && i.traitArgs.isEmpty && i.tyArgs.isEmpty &&
  i.items.all (fun f => f.typeParams.isEmpty && !f.isSpec) &&
  if i.ty.text == state then i.traitPath.isNone
  else
    i.traitPath.map (·.segments.map (·.text)) == some [iface.name.text] &&
    i.items.map (·.name.text) == iface.items.map (·.name.text) &&
    (SourceSem.conformance i.ty.text iface i.items).isNone

private def named (ir : SpockIR.Program) (x : String) (ty : Nat) : Bool :=
  match ir.tys[ty]? with
  | some .int => x == "Int"
  | some .bool => x == "Bool"
  | some (.defn n) => ir.types[n]?.map (·.name) == some x
  | _ => false

private def fieldTy (ir : SpockIR.Program) (l : Layout) (t : TypeExpr) (i : Nat) : Bool :=
  match t, ir.tys[i]? with
  | .mk (.path ⟨[s],_⟩ [u]) _, some (.seq j) =>
    s.text == "Seq" && simple u == some "Int" && integer ir j
  | .mk (.path ⟨[s],_⟩ [k,.mk (.anyTrait ⟨[x],_⟩ []) _]) _, some (.map a b) =>
    s.text == "Map" && simple k == some l.key && x.text == l.iface &&
    named ir l.key a && named ir l.handler b
  | _,_ => (simple t).any (named ir · i)

private def localSite (x : Ident) := (x.text,siteOf x.span)

/-- Read the physical slots of the restricted action body, including
    the synthetic result of a destructuring or terminal action call. -/
private def bodySites (f : FnItem) : Option (List (String × Site)) := do
  let .mk stmts result _ := f.body
  let xs ← stmts.mapM fun
    | .require .. => some []
    | .let_ (.mk (.path ⟨[x],_⟩) _) _ _ _ => some [localSite x]
    | .let_ (.mk (.tuple [.mk (.path ⟨[x],_⟩) _,.mk (.path ⟨[y],_⟩) _]) _) _ _ s =>
      some [("(step)",siteOf s),localSite x,localSite y]
    | _ => none
  let extra := match result with
    | .mk (.any [.mk (.mk (.path ⟨[x],_⟩) _) _ _]
        (.block (.mk [] (.mk (.method ..) s) _))) _ => [localSite x,("(step)",siteOf s)]
    | .mk (.struct _ _ fs _) _ => fs.filterMap fun
      | (_,some (.mk (.mapOf _ _ [.mk (.mk (.path ⟨[x],_⟩) _) _ _]) _)) => some (localSite x)
      | _ => none
    | _ => []
  return xs.flatten ++ extra

private def callable (ir : SpockIR.Program) (d : Ident × FnItem)
    (name : String) (params : Nat) (locals : List SpockIR.Local) (sites : List Site) :
    Option Unit := do
  let (owner,f) := d
  let self := f.selfParam.toList.map fun s => ("self",siteOf s.span,owner.text)
  let args ← f.params.mapM fun | .mk x t _ => do return (x.text,siteOf x.span,← simple t)
  let inputs := self ++ args
  let fields := inputs.map (fun (x,s,_) => (x,s)) ++ (← bodySites f)
  guard (name == owner.text ++ "::" ++ f.name.text && params == inputs.length &&
    locals.map (·.name) == fields.map Prod.fst && sites == fields.map Prod.snd &&
    (inputs.zip locals).all fun ((_,_,t),v) => named ir t v.ty)

/-- Include unused implementations. Compare full lists, including order
    and length, before exposing a selected operation or request slot. -/
def catalog (p : Packet) (sites : ExtraSites) (l : Layout) : Option Unit := do
  let [file] := p.graph.files | none
  let items := file.ast.items
  let ir := p.program
  let [atom] := items.filterMap (fun | .type d => some d | _ => none) | none
  let [iface] := items.filterMap (fun | .trait t => some t | _ => none) | none
  let structs := items.filterMap fun | .struct s => some s | _ => none
  let impls := items.filterMap fun | .impl i => some i | _ => none
  let models := items.filterMap fun | .model m => some m | _ => none
  let .ok model := SourceSem.selectModel p.id.model items | none
  guard (items.length == 2 + structs.length + impls.length + models.length &&
    models.map (·.name.text) == p.graph.models && decide p.graph.models.Nodup &&
    siteOf model.span == sites.model && ir.model.name == model.name.text)
  let ⟨_,[],.atoms,_⟩ := atom | none
  let ⟨key,.atoms labels⟩ ← ir.types[0]? | none
  guard (key == l.key && key == atom.name.text && labels == l.labels &&
    iface.name.text == l.iface && iface.typeParams.isEmpty && iface.laws.isEmpty &&
    iface.keyword == .effect && iface.items.length == 3 &&
    decide (iface.items.map (·.name.text)).Nodup)
  let names := structs.map (·.name.text)
  guard (names == impls.map (·.ty.text) && decide names.Nodup &&
    ir.types.toList.map (·.name) == key :: names &&
    sites.types == (siteOf atom.span,[]) :: structs.map (fun s =>
      (siteOf s.span,s.fields.map (siteOf ·.span))) &&
    impls.all (checkImpl iface l.frame.state.name.text))
  for (s,i) in structs.zipIdx do
    let ⟨_,.struct fs⟩ ← ir.types[i+1]? | none
    guard (s.typeParams.isEmpty && s.derived.isEmpty &&
      s.fields.map (·.name.text) == fs.map (·.name) &&
      (s.fields.zip fs).all fun (src,dst) => fieldTy ir l src.ty dst.ty)
  let ds := impls.flatMap fun i => i.items.map fun f => (i.ty,f)
  let acts := ds.filter (·.2.kind == .action)
  let fns := ds.filter (·.2.kind == .fn)
  guard (ir.consts.isEmpty && Machine.distinct (ds.map (fun (o,f) => o.text ++ "::" ++ f.name.text)) &&
    ir.actions.size == acts.length && sites.actions.length == acts.length &&
    ir.fns.size == fns.length && sites.fns.length == fns.length &&
    p.sites.actions.toList == acts.map (siteOf ·.2.span) &&
    p.sites.fns.toList == fns.map (siteOf ·.2.span))
  for d in acts, a in ir.actions.toList, ss in sites.actions do
    callable ir d a.name a.params a.locals ss
  for d in fns, f in ir.fns.toList, ss in sites.fns do
    callable ir d f.name f.params f.locals ss
    guard ((simple d.2.ret).any (named ir · f.ret))

end F0029.RustSearch.ReadBack.Keyed
