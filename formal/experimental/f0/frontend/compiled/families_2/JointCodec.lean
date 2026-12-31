import FamilyCodec
import CheckStep
import ComposeCheck
import StepBehavior
import Refinement

/-! Untrusted framing. All fields use the same bounded temporal cursor,
including nested proofs. No source path is opened by the decoder. -/
namespace F0.V11.Compiled.Joint
open Temporal.Controls (Put nat vector putTree putV putTable putWay putRow putArc putEmpty)
open Temporal (Parse octet vectorOf maxDepth maxDigits maxUnits)

private def num := Temporal.number maxDigits
private def val := Temporal.value maxDepth
private def putVal := putV maxDepth

private def text : Put String := fun b s => do
  if s.utf8ByteSize > Temporal.maxLength then throw "string length"
  return (← nat b s.utf8ByteSize) ++ s.toUTF8

private def stringOf : Parse String := fun c => do
  let (xs, c) ← vectorOf octet c
  let some s := String.fromUTF8? ⟨(xs.map Nat.toUInt8).toArray⟩ | throw "utf8"
  return (s, c)

private def putKey : Put Occurrence := fun b k => do
  nat (← nat b k.position) k.index

private def key : Parse Occurrence := fun c => do
  let (p, c) ← num c
  let (i, c) ← num c
  return (⟨p, i⟩, c)

private def option {α} (put : Put α) : Put (Option α)
  | b, none => .ok (b.push 0)
  | b, some a => put (b.push 1) a

private def optionalOf {α} (one : Parse α) : Parse (Option α) := fun c => do
  let (tag, c) ← octet c
  match tag with
  | 0 => return (none, c)
  | 1 =>
    let (a, c) ← one c
    return (some a, c)
  | _ => throw "option tag"

private def putListing : Put Listing := fun b l => do
  vector text (← nat b l.position) l.names

private def listingOf : Parse Listing := fun c => do
  let (p, c) ← num c
  let (xs, c) ← vectorOf stringOf c
  return (⟨p, xs⟩, c)

private def parse {α} (tag : Nat) (one : Parse α) (bytes : ByteArray) : Except String α := do
  let _ ← Families.sized bytes
  let (t, c) ← octet ⟨bytes, 0, maxUnits⟩
  if t != tag then throw "family"
  let (e, c) ← one c
  if c.pos != bytes.size then throw "trailing"
  return e

def encodeStep (label : Listing) (e : StepEvidence) : Except String ByteArray := do
  let b ← putListing (ByteArray.empty.push 10) label
  match e with
  | .tree t rows => Families.sized (← vector (vector putVal) (← putTree (b.push 0) t) rows)
  | .state tr i => Families.sized (← nat (← vector putVal (b.push 1) tr) i)
  | .edge tr i => Families.sized (← nat (← vector putVal (b.push 2) tr) i)

def decodeStep : ByteArray → Except String (Listing × StepEvidence) :=
  parse 10 fun c => do
    let (label, c) ← listingOf c
    let (tag, c) ← octet c
    match tag with
    | 0 =>
      let (t, c) ← Temporal.tree maxDepth c
      let (rows, c) ← vectorOf (vectorOf val) c
      return ((label, .tree t rows), c)
    | 1 | 2 =>
      let (tr, c) ← vectorOf val c
      let (i, c) ← num c
      return ((label, if tag == 1 then .state tr i else .edge tr i), c)
    | _ => throw "step tag"

private def putBinding : Put Handle.Binding := fun b x => do
  nat (← text (← text b x.effect) x.handler) x.position

private def binding : Parse Handle.Binding := fun c => do
  let (e, c) ← stringOf c
  let (h, c) ← stringOf c
  let (i, c) ← num c
  return (⟨e, h, i⟩, c)

private def putPlace : Put Import.Place := fun b p => do nat (← text b p.file) p.index

private def place : Parse Import.Place := fun c => do
  let (f, c) ← stringOf c
  let (i, c) ← num c
  return (⟨f, i⟩, c)

private def putOrigin : Put Import.Origin
  | b, .entry f m i => do nat (← text (← text (b.push 0) f) m) i
  | b, .value p => putPlace (b.push 1) p
  | b, .given p i => do nat (← putPlace (b.push 2) p) i

private def origin : Parse Import.Origin := fun c => do
  let (tag, c) ← octet c
  match tag with
  | 0 =>
    let (f, c) ← stringOf c
    let (m, c) ← stringOf c
    let (i, c) ← num c
    return (.entry f m i, c)
  | 1 =>
    let (p, c) ← place c
    return (.value p, c)
  | 2 =>
    let (p, c) ← place c
    let (i, c) ← num c
    return (.given p i, c)
  | _ => throw "origin tag"

private def putCopy : Put Import.Copy := fun b x => do
  text (← text (← text b x.effect) x.handler) x.name

private def copyOf : Parse Import.Copy := fun c => do
  let (e, c) ← stringOf c
  let (h, c) ← stringOf c
  let (n, c) ← stringOf c
  return (⟨e, h, n⟩, c)

private def putLocations : Put ComposeMap.Locations := fun b l => do
  let b ← vector putPlace b l.items
  vector putCopy (← vector putOrigin b l.origins) l.copies

private def locations : Parse ComposeMap.Locations := fun c => do
  let (ps, c) ← vectorOf place c
  let (os, c) ← vectorOf origin c
  let (cs, c) ← vectorOf copyOf c
  return (⟨ps, os, cs⟩, c)

def encodeCompose (e : ComposeMap.Evidence) : Except String ByteArray := do
  let b ← vector putBinding (ByteArray.empty.push 11) e.bindings
  let b ← option putLocations b e.locations
  match e.proof with
  | .tree t => Families.sized (← putTree (b.push 0) t)
  | .state tr i => Families.sized (← nat (← vector putVal (b.push 1) tr) i)

def decodeCompose : ByteArray → Except String ComposeMap.Evidence :=
  parse 11 fun c => do
    let (bs, c) ← vectorOf binding c
    let (ls, c) ← optionalOf locations c
    let (tag, c) ← octet c
    match tag with
    | 0 =>
      let (t, c) ← Temporal.tree maxDepth c
      return (⟨.tree t, bs, ls⟩, c)
    | 1 =>
      let (tr, c) ← vectorOf val c
      let (i, c) ← num c
      return (⟨.state tr i, bs, ls⟩, c)
    | _ => throw "composition tag"

private def putLabel : Put RefinementBinding := fun b r => do
  let b ← vector text (← putKey b r.slot) r.specPath
  let b ← vector text b r.mapPath
  let b ← text (← text b r.specFile) r.mapFile
  text (← text b r.initFile) r.nextFile

private def labelOf : Parse RefinementBinding := fun c => do
  let (k, c) ← key c
  let (spec, c) ← vectorOf stringOf c
  let (path, c) ← vectorOf stringOf c
  let (sf, c) ← stringOf c
  let (mf, c) ← stringOf c
  let (ini, c) ← stringOf c
  let (nxt, c) ← stringOf c
  return (⟨k, spec, path, sf, mf, ini, nxt⟩, c)

def encodeRefine (labels : List RefinementBinding) (e : RefinementEvidence) : Except String ByteArray := do
  let b ← vector putLabel (ByteArray.empty.push 12) labels
  match e with
  | .holds t => Families.sized (← putTree (b.push 0) t)
  | .fails tr f =>
    let tag := match f with | .start _ => 1 | .step _ => 2
    Families.sized (← putKey (← vector putVal (b.push tag) tr) f.at_)

def decodeRefine : ByteArray → Except String (List RefinementBinding × RefinementEvidence) :=
  parse 12 fun c => do
    let (ls, c) ← vectorOf labelOf c
    let (tag, c) ← octet c
    match tag with
    | 0 =>
      let (t, c) ← Temporal.tree maxDepth c
      return ((ls, .holds t), c)
    | 1 | 2 =>
      let (tr, c) ← vectorOf val c
      let (k, c) ← key c
      return ((ls, .fails tr (if tag == 1 then .start k else .step k)), c)
    | _ => throw "refinement tag"

private def putInstance : Put Instance := fun b i => do
  let b ← putKey b i.at_
  let b ← vector text (b.push (if i.strong then 1 else 0)) i.names
  vector putVal b i.values

private def instanceOf : Parse Instance := fun c => do
  let (k, c) ← key c
  let (strong, c) ← octet c
  if strong > 1 then throw "strength"
  let (ns, c) ← vectorOf stringOf c
  let (vs, c) ← vectorOf val c
  return (⟨k, strong == 1, ns, vs⟩, c)

-- Each occurrence carries its ordered conjuncts. Share the state tree once.
private def putPart : Put Proof := fun b p => do
  let b ← putTable putWay b p.ways
  let b ← putTable (vector putRow) b p.nodes
  Families.sized (← putEmpty (← vector putArc b p.arcs) p.empty)

private def partOf : Parse Proof := fun c => do
  let (ws, c) ← Temporal.table Temporal.way maxDepth c
  let (ns, c) ← Temporal.table (vectorOf Temporal.row) maxDepth c
  let (es, c) ← vectorOf Temporal.arc c
  let (dead, c) ← Temporal.emptyCert maxDepth c
  return (⟨ws, ns, es, dead⟩, c)

private def putProduct : Put (Occurrence × Products) := fun b x => do
  let .parts ps := x.2 | throw "expected split products"
  vector putPart (← putKey b x.1) ps

private def productOf : Parse (Occurrence × Products) := fun c => do
  let (k, c) ← key c
  let (ps, c) ← vectorOf partOf c
  return ((k, .parts ps), c)

def encodeDuties (e : StepBehavior.Evidence) : Except String ByteArray := do
  let b ← putTree (ByteArray.empty.push 13) e.states
  let b ← option putListing b e.steps
  let b ← vector putInstance b e.fairness
  Families.sized (← vector putProduct (← vector putKey b e.views) e.products)

def decodeDuties : ByteArray → Except String StepBehavior.Evidence :=
  parse 13 fun c => do
    let (t, c) ← Temporal.tree maxDepth c
    let (l, c) ← optionalOf listingOf c
    let (fs, c) ← vectorOf instanceOf c
    let (vs, c) ← vectorOf key c
    let (ps, c) ← vectorOf productOf c
    return (⟨t, l, fs, vs, ps⟩, c)

end F0.V11.Compiled.Joint
