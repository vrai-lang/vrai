import SemSystem

/- Unsigned #577 proposal. This module knows only the source reading. -/
namespace ProofSource
open SourceSem Surface

def version := "vrai.proof-source/2"

structure Request where
  entry : Nat
  index : Nat
  path : List String
  written : Nat × Nat
  declaration : Nat × Nat

structure RangeSite where
  field : Nat
  name : String
  site : Nat × Nat
  lower : Int
  upper : Int

-- List positions are the source ordinals. A key carries its atom domain,
-- and a value carries its variant identity, even in a singleton map.
structure Atoms where
  domain : String
  labels : List String

structure Constructor where
  name : String
  declaration : Nat × Nat

inductive Layout where
  | integer
  | bounded (lo hi : Int)
  | atom (atoms : Atoms)
  | table (keys : Atoms) (variant : String) (constructors : List Constructor)

inductive Cell where
  | integer (z : Int)
  | atom (domain : String) (ordinal : Nat)
  | table (domain variant : String) (entries : List (Nat × Nat))

structure Binding where
  owner : String
  fields : List String
  layout : List Layout
  starts : List (List Cell)
  assumptions : List Request
  predicates : List Request
  generated : List RangeSite
  slots : List Scope.Slot
  deadlock : Bool
  explicitSite : Option (Nat × Nat × Nat)

structure Packet where
  tag : String
  graph : Graph
  model : String
  binding : Binding

def request (r : Scope.RequestOcc × FnItem) : Request :=
  ⟨r.1.entry, r.1.index, r.1.key, (r.1.span.lo,r.1.span.hi), (r.2.span.lo,r.2.span.hi)⟩

private def distinct (xs : List String) :=
  !xs.isEmpty && xs.length ≤ 32 && xs.eraseDups == xs

private def atoms (c : Ctx) (t : TypeExpr) : Option Atoms := do
  let d ← typeName? t
  let some (.atoms name) := ofType c t | none
  let [(_,ls)] := c.frame.domains.filter (·.1 == d) | none
  guard (name == d && distinct ls && !(c.frame.variants.any (·.1 == d)))
  let .ok vs := typeDomain c t | none
  guard (vs = (List.range ls.length).map (Val.atom d ·))
  return ⟨d,ls⟩

private def layoutOf (c : Ctx) (t : TypeExpr) : Option Layout := do
  match t with
  | .mk (.range lo hi inc) _ =>
    let .ok (a,b) := boundOf lo hi inc | none
    return .bounded a b
  | .mk (.path ⟨[m],_⟩ [k,v]) _ =>
    guard (m.text == "Map")
    let keys ← atoms c k
    let variant ← typeName? v
    let some (.variant name) := ofType c v | none
    let [(_,labels)] := c.frame.variants.filter (·.1 == variant) | none
    let [(_,cs)] := c.frame.ctors.filter (·.1 == variant) | none
    guard (variant == name && distinct labels && cs.map (·.name.text) == labels)
    let .ok vs := typeDomain c v | none
    guard (vs = (List.range cs.length).map (Val.ctor variant · .nil))
    let constructors ← cs.mapM fun decl => do
      let .none := decl.payload | none
      return Constructor.mk decl.name.text (decl.span.lo,decl.span.hi)
    return .table keys variant constructors
  | _ =>
    if typeName? t == some "Int" then return .integer
    return .atom (← atoms c t)

private def encodeCell : Layout → Val → Option Cell
  | .integer, .int z | .bounded .., .int z => some (.integer z)
  | .atom a, .atom d i => do
    guard (a.domain == d && i < a.labels.length)
    return .atom d i
  | .table a t cs, .map ks vs => do
    let ordinals := List.range a.labels.length
    guard (ks.toList = ordinals.map (Val.atom a.domain ·) ∧ vs.toList.length = ordinals.length)
    let entries ← (ordinals.zip vs.toList).mapM fun (key,v) => do
      let .ctor name j .nil := v | none
      guard (name == t && j < cs.length)
      return (key,j)
    return .table a.domain t entries
  | _, _ => none

-- One physical slot covers all generated occurrences before written requests.
def binding (g : Graph) (m : String) : Option Binding := do
  let .ready c vs := load g m | none
  let fr := c.frame
  let owner := fr.state.name.text
  let fields := fr.state.fields.map (·.name.text)
  guard (g.models.contains m && !fields.isEmpty && fields.eraseDups == fields)
  guard (!vs.isEmpty && vs.length ≤ 32)
  let layout ← fr.state.fields.mapM fun f => layoutOf c f.ty
  let starts ← vs.mapM fun v => do
    let .record ty names xs := v | none
    guard (ty == owner && names == fields && xs.toList.length == fields.length)
    (layout.zip xs.toList).mapM fun (l,x) => encodeCell l x
  let mut ranges := []
  for (f,i) in fr.state.fields.zipIdx do
    match f.ty with
    | .mk (.range lo hi inc) s =>
      let .ok (a,b) := boundOf lo hi inc | none
      ranges := ranges ++ [RangeSite.mk i f.name.text (s.lo,s.hi) a b]
    | _ => pure ()
  let slots := (if ranges.isEmpty then [] else [Scope.Slot.generated]) ++
    fr.requests.map (fun r => Scope.Slot.request r.1.index)
  let site := match fr.deadlock with
    | .absent => none
    | .explicit i _ s => some (i,s.lo,s.hi)
  return ⟨owner,fields,layout,starts,fr.assumptions.map request,fr.requests.map request,
    ranges,slots,fr.deadlock.enabled,site⟩

structure Admitted (g : Graph) (m : String) (p : Packet) : Prop where
  contract : p.tag = version
  original : p.graph = g
  selected : p.model = m
  exactBinding : binding g m = some p.binding

structure Certifies (g : Graph) (m : String) (p : Packet) : Prop where
  admitted : Admitted g m p
  safe : Safe g m

end ProofSource
