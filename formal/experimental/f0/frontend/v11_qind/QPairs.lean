import QInfer

/-!
Untrusted pairwise abstraction. Give each possible cell value a bit.
Row x of the relation records the values seen together with x. Propagate
pairs, without enumerating combinations of states. An absent pair is only
a proposal. The proof checks the selected exclusions against every step.
-/
namespace F0.V11.QInd.Infer
open Sym Sym.Make

abbrev Facts := Array (Nat × V)
abbrev Pairs := Array Nat
abbrev Ban := Nat × Nat

def factList (b : Box) : Option Facts := do
  let mut xs := #[]
  for (d,i) in b.dom.doms.zipIdx do
    let .fin vs := d | none
    for v in vs do xs := xs.push (i,v)
  return xs

def fixed (xs : Facts) (c : Cube) : List Nat :=
  (List.range xs.size).filter fun i => (xs[i]?).any (old c)

def bits (vs : List Nat) := vs.foldl (fun x i => x ||| (1 <<< i)) (0 : Nat)

structure Row where
  guard_ : List Nat
  fault : Bool
  frame : Nat
  /-- Each possible new value, with an optional required old value. -/
  writes : List (Nat × Option Nat)

def row (xs : Facts) (c : Cube) (post : Option (List Sv)) : Row := Id.run do
  let g := fixed xs c
  let some σ := post | return ⟨g,true,0,[]⟩
  let mut frame := 0
  let mut writes := []
  for ((i,v),x) in xs.toList.zipIdx do
    let some w := nth σ i | continue
    if sameCell i w then
      frame := frame ||| (1 <<< x)
    else if let some u := w.known c then
      if v.same u then writes := (x,none) :: writes
    else if let .cell j := w then
      if let some y := xs.findIdx? (fun (k,z) => k == j && v.same z) then
        writes := (x,some y) :: writes
    else if let .con k [.cell j] := w then
      if let .con l [u] := v then
        if k == l then
          if let some y := xs.findIdx? (fun (m,z) => m == j && u.same z) then
            writes := (x,some y) :: writes
    else writes := (x,none) :: writes
  return ⟨g,false,frame,writes⟩

def rows (xs : Facts) (b : Box) (p : Program) : List Row :=
  (b.next p).flatMap fun t => (leaves b p t [] (b.dom.doms.length+1) b.dom).flatMap fun (c,ws) =>
    match ws with
    | none => [row xs c none]
    | some us => us.map fun σ => row xs c (some σ)

def adjacent (a : Pairs) (i : Nat) := a[i]?.getD 0

def spread (a : Pairs) (r : Row) : Pairs := Id.run do
  if r.fault then return a
  let all := (1 <<< a.size) - 1
  let may := r.guard_.foldl (fun mask i => mask &&& adjacent a i) all
  if !r.guard_.all may.testBit then return a
  let mut out := a
  for (x,p) in r.writes do
    if p.any (!may.testBit ·) then continue
    let co := (p.map (adjacent a)).getD all
    let mut mask := may &&& r.frame &&& co
    for (y,q) in r.writes do
      if !q.any (fun i => !(may.testBit i && co.testBit i)) then mask := mask ||| (1 <<< y)
    out := out.modify x (· ||| mask)
    for i in [:a.size] do
      if mask.testBit i then out := out.modify i (· ||| (1 <<< x))
  return out

def propagate (xs : Facts) (b : Box) (p : Program) (rs : List Row) : Pairs := Id.run do
  let mut a := Array.replicate xs.size 0
  for v in p.starts do
    if !b.accepts blank (.val v) then continue
    let σ := extract blank sameDepth b.shape (.val v)
    let start := (List.range xs.size).filter fun i => (xs[i]?).any fun (j,u) =>
      ((nth σ j).bind (Sv.known blank)).any (V.same u)
    let mask := bits start
    for i in start do a := a.modify i (· ||| mask)
  for _ in [:xs.size*xs.size] do
    let next := rs.foldl spread a
    if next == a then break
    a := next
  return a

def ban (a : Pairs) (g : List Nat) : Option Ban := do
  for x in g do
    if !(adjacent a x).testBit x then return (x,x)
  for x in g do
    for y in g do
      if !(adjacent a x).testBit y then return (min x y,max x y)
  none

def requireBan (a : Pairs) (g : List Nat) (need : List Ban) : Option (List Ban) := do
  if need.any (fun (x,y) => g.contains x && g.contains y) then return need
  return (← ban a g) :: need

def Row.inputs (r : Row) (x : Nat) : List (Option Nat) :=
  if r.frame.testBit x then [some x] else r.writes.filterMap fun (y,q) => if x == y then some q else none

/-- Pull back only the exclusions needed to avoid faults and to make
progress. Unchanged cells carry their exclusion across directly. -/
def support (xs : Facts) (a : Pairs) (rs : List Row) (seeds : List Ban) : Option (List FactPair) := do
  let mut need := seeds.eraseDups
  for r in rs do
    if r.fault then need ← requireBan a r.guard_ need
  let mut i := 0
  for _ in [:xs.size*xs.size] do
    let some (x,y) := need[i]? | break
    i := i+1
    for r in rs do
      if r.fault || r.frame.testBit x && r.frame.testBit y then continue
      for u in r.inputs x do
        for v in r.inputs y do
          let g := r.guard_ ++ u.toList ++ v.toList
          if g.any fun j => g.any fun k => j != k && (xs[j]?.map Prod.fst == xs[k]?.map Prod.fst) then
            continue
          if !need.any (fun (j,k) => g.contains j && g.contains k) then
            need := need ++ [← ban a g]
  need.mapM fun (x,y) => return (← xs[x]?, ← xs[y]?)

end F0.V11.QInd.Infer
