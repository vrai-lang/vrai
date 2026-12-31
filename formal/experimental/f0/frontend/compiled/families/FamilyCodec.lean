import TemporalLoopControls
import BehaviorCheck
import BranchCheck
import PastCheck

/-! Experimental transport for the four-family measurement. Temporal already
has a byte interface. The other checkers take typed evidence, so only this
untrusted adapter supplies their framing. Reuse the temporal encoders from
the controls and their bounded parsers. No checker imports this module. -/

namespace F0.V11.Compiled.Families

open Temporal.Controls
open Temporal (Cursor Parse maxDepth maxBytes maxUnits maxDigits octet vectorOf)

-- Tags 0, 1 and 2 belong exclusively to the two existing Temporal
-- checkers. The outer tag never chooses the family, only the source does.
inductive Kind where
  | temporal | behavior | branch | past
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .temporal => "Temporal"
  | .behavior => "Behavior"
  | .branch => "Branch"
  | .past => "Past"

def sized (b : ByteArray) : Except String ByteArray :=
  if b.size > maxBytes then .error s!"bytes {b.size} > {maxBytes}" else .ok b

private def start (tag : UInt8) (k : Occurrence) : Except String ByteArray := do
  nat (← nat (ByteArray.empty.push tag) k.position) k.index

private def readNat := Temporal.number maxDigits

private def parse {α} (bytes : ByteArray) (one : Nat → Occurrence → Parse α) :
    Except String (Occurrence × α) := do
  let _ ← sized bytes
  let (tag, c) ← octet ⟨bytes, 0, maxUnits⟩
  let (pos, c) ← readNat c
  let (idx, c) ← readNat c
  let k : Occurrence := ⟨pos, idx⟩
  let (a, c) ← one tag k c
  if c.pos != bytes.size then throw "trailing"
  return (k, a)

private def putLoop (b : ByteArray) (l : Loop V) : Except String ByteArray := do
  nat (← vector (putV maxDepth) b l.states) l.stem.length

private def readLoop (c : Cursor) : Except String (Loop V × Cursor) := do
  let (vs, c) ← vectorOf (Temporal.value maxDepth) c
  let (back, c) ← readNat c
  let some l := Loop.of vs (.back back) | throw "return index"
  return (l, c)

-- Only whole products are produced. Use the exact temporal proof payload
-- with the same cursor for the header, cover, ways, nodes, arcs and empty.
def encodeBehavior (k : Occurrence) : BehaviorEvidence → Except String ByteArray
  | .holds t (.whole p) => do
    sized ((← start 3 k) ++ (← encode ⟨t, p⟩))
  | .holds _ (.parts _) => .error "conjunct products"
  | .refuted l none => do sized (← putLoop (← start 4 k) l)
  | .refuted l (some t) => do sized (← putLoop (← putTree (← start 5 k) t) l)

def decodeBehavior (b : ByteArray) : Except String (Occurrence × BehaviorEvidence) :=
  parse b fun tag _ c => do
    match tag with
    | 3 =>
      let (t, c) ← Temporal.tree maxDepth c
      let (ws, c) ← Temporal.table Temporal.way maxDepth c
      let (ns, c) ← Temporal.table (vectorOf Temporal.row) maxDepth c
      let (es, c) ← vectorOf Temporal.arc c
      let (dead, c) ← Temporal.emptyCert maxDepth c
      return (.holds t (.whole ⟨ws, ns, es, dead⟩), c)
    | 4 =>
      let (l, c) ← readLoop c
      return (.refuted l none, c)
    | 5 =>
      let (t, c) ← Temporal.tree maxDepth c
      let (l, c) ← readLoop c
      return (.refuted l (some t), c)
    | _ => throw "family"

private def putMarks (b : ByteArray) : Marks → Except String ByteArray
  | .leaf => .ok (b.push 0)
  | .two x y => do putMarks (← putMarks (b.push 1) x) y
  | .ranked r x => do putMarks (← putTable nat (b.push 2) r) x

private def readMarks : Nat → Parse Marks
  | 0, _ => .error "marks depth"
  | d + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.leaf, c)
    | 1 =>
      let (x, c) ← readMarks d c
      let (y, c) ← readMarks d c
      return (.two x y, c)
    | 2 =>
      let (r, c) ← Temporal.table readNat maxDepth c
      let (x, c) ← readMarks d c
      return (.ranked r x, c)
    | _ => throw "marks tag"

abbrev BranchPayload := Tree × Marks × BranchAnswer

def encodeBranch (k : Occurrence) (e : BranchPayload) : Except String ByteArray := do
  let (t, x, answer) := e
  let b ← putMarks (← putTree (← start 6 k) t) x
  match answer with
  | .holds => sized (b.push 0)
  | .start v => sized (← putV maxDepth (b.push 1) v)
  | .path vs => sized (← vector (putV maxDepth) (b.push 2) vs)

def decodeBranch (b : ByteArray) : Except String (Occurrence × BranchPayload) :=
  parse b fun tag _ c => do
    if tag != 6 then throw "family"
    let (t, c) ← Temporal.tree maxDepth c
    let (x, c) ← readMarks maxDepth c
    let (answer, c) ← octet c
    match answer with
    | 0 => return ((t, x, .holds), c)
    | 1 =>
      let (v, c) ← Temporal.value maxDepth c
      return ((t, x, .start v), c)
    | 2 =>
      let (vs, c) ← vectorOf (Temporal.value maxDepth) c
      return ((t, x, .path vs), c)
    | _ => throw "branch answer"

private def putMemo (b : ByteArray) : Memo → Except String ByteArray
  | .leaf => .ok (b.push 0)
  | .node now x y => do putMemo (← putMemo (b.push (if now then 2 else 1)) x) y

private def readMemo : Nat → Parse Memo
  | 0, _ => .error "memo depth"
  | d + 1, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, c)
    if tag > 2 then throw "memo tag"
    let (x, c) ← readMemo d c
    let (y, c) ← readMemo d c
    return (.node (tag == 2) x y, c)

def encodePast (k : Occurrence) : PastMemo.Evidence → Except String ByteArray
  | .tree t (.past hs) => do
    sized (← putTable (vector putMemo) (← putTree (← start 7 k) t) hs)
  | .tree t (.due d) => do
    let b ← putTree (← start 8 k) t
    sized (← putTable nat (← nat b d.changes) d.left)
  | .loop l x => do
    let b ← putLoop (← start 9 k) l
    sized (← nat (← nat b x.at_) x.far)

def decodePast (b : ByteArray) : Except String (Occurrence × PastMemo.Evidence) :=
  parse b fun tag _ c => do
    match tag with
    | 7 =>
      let (t, c) ← Temporal.tree maxDepth c
      let (hs, c) ← Temporal.table (vectorOf (readMemo maxDepth)) maxDepth c
      return (.tree t (.past hs), c)
    | 8 =>
      let (t, c) ← Temporal.tree maxDepth c
      let (bound, c) ← readNat c
      let (left, c) ← Temporal.table readNat maxDepth c
      return (.tree t (.due ⟨bound, left⟩), c)
    | 9 =>
      let (l, c) ← readLoop c
      let (at_, c) ← readNat c
      let (far, c) ← readNat c
      return (.loop l ⟨at_, far⟩, c)
    | _ => throw "family"

end F0.V11.Compiled.Families
