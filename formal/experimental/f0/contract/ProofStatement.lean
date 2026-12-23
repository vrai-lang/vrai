import SemSystem

/- Unsigned #577 proposal. This module knows only the source reading. -/
namespace ProofSource
open SourceSem Surface

def version := "vrai.proof-source/1"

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

structure Binding where
  owner : String
  fields : List String
  starts : List (List Int)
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

-- Only plain Int and directly written literal ranges. One physical slot
-- covers all generated occurrences, ahead of the written predicate list.
def binding (g : Graph) (m : String) : Option Binding := do
  let .ready c vs := load g m | none
  let fr := c.frame
  let owner := fr.state.name.text
  let fields := fr.state.fields.map (·.name.text)
  guard (g.models.contains m && !fields.isEmpty && fields.eraseDups == fields)
  guard (!vs.isEmpty && vs.length ≤ 32)
  let starts ← vs.mapM fun v => do
    let .record ty names xs := v | none
    guard (ty == owner && names == fields && xs.toList.length == fields.length)
    xs.toList.mapM fun | .int z => some z | _ => none
  let mut ranges := []
  for (f,i) in fr.state.fields.zipIdx do
    match f.ty with
    | .mk (.range lo hi inc) s =>
      let .ok (a,b) := boundOf lo hi inc | none
      ranges := ranges ++ [RangeSite.mk i f.name.text (s.lo,s.hi) a b]
    | t => guard (typeName? t == some "Int")
  let slots := (if ranges.isEmpty then [] else [Scope.Slot.generated]) ++
    fr.requests.map (fun r => Scope.Slot.request r.1.index)
  let site := match fr.deadlock with
    | .absent => none
    | .explicit i _ s => some (i,s.lo,s.hi)
  return ⟨owner,fields,starts,fr.assumptions.map request,fr.requests.map request,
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
