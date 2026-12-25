import SymRefine

/-!
# What a cube still leaves open

Bounds of the cells of a cube, for the audit of a symbolic proof. Nothing here is part of a proof.
-/

namespace F0.V11.Sym.General

/-- The least and the greatest number that a cell can hold, where one is known. -/
abbrev Span := Option Int × Option Int

def isNumber : V → Bool
  | .int _ | .bool _ => true
  | _ => false

def spanOf : Dom → Span
  | .fin (v :: vs) => if (v :: vs).all isNumber then
      let ns := vs.map num
      (some (ns.foldl min (num v)), some (ns.foldl max (num v))) else (none, none)
  | .mark .. => (some 0, some 1)
  | _ => (none, none)

/-- The least value of `a · x`. -/
def leastOf (a : Int) (s : Span) : Option Int := if a ≥ 0 then s.1.map (a * ·) else s.2.map (a * ·)

/-- What one fact `k + Σ a · x ≤ 0` says of each of its cells, given the spans of the others. -/
def tighten (spans : Array Span) (f : Atom) : Array Span := Id.run do
  let mut out := spans
  for ((a, i), at_) in f.ts.zipIdx do
    if a == 0 then continue
    let rest := f.ts.zipIdx.foldl (init := some f.k) fun sum ((b, j), k) =>
      if k == at_ then sum else do pure ((← sum) + (← leastOf b (spans[j]?.getD (none, none))))
    let some rest := rest | continue
    let (lo, hi) := out[i]?.getD (none, none)
    if a > 0 then
      let top := (-rest).fdiv a
      out := out.setIfInBounds i (lo, some (hi.elim top (min top)))
    else
      let low := -((-rest).fdiv (-a))
      out := out.setIfInBounds i (some (lo.elim low (max low)), hi)
  return out

/-- No state is in the cube. -/
def empty (c : Cube) (spans : Array Span) : Bool :=
  spans.any (fun | (some lo, some hi) => decide (hi < lo) | _ => false) || c.doms.any fun | .fin [] => true | _ => false

/-- The most rounds over the facts. -/
def rounds : Nat := 256

/-- Bounds from the domains and from all facts together, and whether another round would add nothing. Two facts can
raise a bound by one in each round without an end. Then the bounds are true and could be closer. -/
def spansIn (c : Cube) : Array Span × Bool := Id.run do
  let mut spans := (c.doms.map spanOf).toArray
  for _ in [0:rounds] do
    let old := spans
    for f in c.facts do spans := tighten spans f
    if spans == old || empty c spans then return (spans, true)
  return (spans, false)

def spansOf (c : Cube) : Array Span := (spansIn c).1

/-- The cube leaves this cell at most one value. -/
def fixed (c : Cube) (spans : Array Span) (i : Nat) : Bool :=
  let (lo, hi) := spans[i]?.getD (none, none)
  let inside := fun (v : V) => !isNumber v ||
    (lo.all (fun a => decide (a ≤ num v)) && hi.all (fun b => decide (num v ≤ b)))
  match nth c.doms i with
  | some (.fin vs) => decide ((vs.filter inside).length ≤ 1)
  | some .int => match lo, hi with
    | some a, some b => decide (a ≥ b)
    | _, _ => false
  | some .any => false
  | some (.mark ..) | none => true

def bitCells : Bit → List Nat
  | .lit _ => []
  | .cell i => [i]
  | .any is => is

partial def cellsIn : Sv → List Nat
  | .val _ => []
  | .cell i => [i]
  | .con _ as => (as.map cellsIn).flatten
  | .list xs => (xs.map cellsIn).flatten
  | .lin _ ts => ts.map (·.2)
  | .pick gs xs => (gs.map bitCells).flatten ++ (xs.map cellsIn).flatten

/-- The cells of a term that can differ, before any case. -/
def openCells (c : Cube) (s : Sv) : List Nat :=
  let spans := spansOf c
  (cellsIn s).eraseDups.filter fun i => !fixed c spans i

/-- A form that gives every assignment of its cells another number, like the digits of a code. One question about it
is a question about all of them at once. -/
def packed (c : Cube) (a : Atom) : Bool := Id.run do
  let spans := spansOf c
  let mut terms : Array (Nat × Option Nat) := #[]
  for (b, i) in a.ts do
    if b == 0 then continue
    match spans[i]?.getD (none, none) with
    | (some lo, some hi) => if lo < hi then terms := terms.push (b.natAbs, some (hi - lo).toNat)
    | _ => terms := terms.push (b.natAbs, none)
  if terms.size < 2 then return false
  let mut sum := 0
  for ((b, width), k) in (terms.qsort fun x y => x.1 < y.1).toList.zipIdx do
    if b ≤ sum then return false
    match width with
    | some w => sum := sum + b * w
    | none => if k + 1 < terms.size then return false
  return true

/-- The parts of a value that can differ between the values of a list, if they differ as they like: one list for each
constructor and length, and any choice of parts is in it. Other lists relate the parts to each other. -/
partial def rectangular (vs : List V) : Bool := Id.run do
  let parts : V → Option (Nat × List V)
    | .con t as => some (t + 1, as)
    | .list xs => some (0, xs)
    | _ => none
  let split := vs.filterMap parts
  let whole := (vs.filterMap fun | .list xs => some xs | _ => none).flatten.eraseDups
  let subsets := split.length == vs.length && split.all (·.1 == 0) && vs.eraseDups.length == 2 ^ whole.length &&
    split.all fun (_, xs) => xs.eraseDups.length == xs.length
  if subsets then return true
  let mut left := split
  while true do
    let (t, as) :: _ := left | break
    let (these, others) := left.partition fun (u, bs) => u == t && bs.length == as.length
    left := others
    let columns := (List.range as.length).map fun i => (these.filterMap fun (_, bs) => bs[i]?).eraseDups
    if (these.eraseDups.length != columns.foldl (fun n c => n * c.length) 1) || !columns.all rectangular then return false
  return true

/-- A value with two parts or more. -/
def composite (v : V) : Bool := match v with
  | .con _ (_ :: _ :: _) | .list (_ :: _ :: _) => true
  | _ => false

/-- A number, and not one that only tells two things apart. -/
def isCount (root : Cube) (i : Nat) : Bool := match nth root.doms i with
  | some (.fin vs) => vs.length > 2 && vs.any (· matches .int _)
  | some .int => true
  | _ => false

/-- How many values the cube leaves this cell, if there is a bound. -/
def widthOf (c : Cube) (spans : Array Span) (i : Nat) : Option Nat :=
  let (lo, hi) := spans[i]?.getD (none, none)
  let inside := fun (v : V) => !isNumber v || (lo.all (fun a => decide (a ≤ num v)) && hi.all (fun b => decide (num v ≤ b)))
  match nth c.doms i with
  | some (.fin vs) => some (vs.filter inside).length
  | some .int => match lo, hi with
    | some a, some b => some (b - a + 1).toNat
    | _, _ => none
  | some .any => none
  | some (.mark ..) | none => some 1

/-- The same, with every number above `most` given as the next one. -/
def sizeOf_ (c : Cube) (spans : Array Span) (most : Nat) (i : Nat) : Nat :=
  ((widthOf c spans i).map (min · (most + 1))).getD (most + 1)

/-- A case that has `here` of the `all` values of a number has a block of them: at most a third, or one or two of more.
However a range is cut into three parts or more, whatever their sizes, one of them is such a block. A number without
a bound has infinitely many blocks of any size. -/
def isBlock (all here : Option Nat) : Bool := match all, here with
  | _, none => false
  | none, some _ => true
  | some n, some k => decide (k ≤ 1) || decide (k ≤ 2) && decide (n > 2) || decide (3 * k ≤ n)

end F0.V11.Sym.General
