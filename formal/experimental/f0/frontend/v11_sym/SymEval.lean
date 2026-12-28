import SymLinear

/-!
# The symbolic evaluator

`sev` evaluates the same `Core` terms as `V11Core.eval`, rule for rule and at the same fuel, on
terms with unknown cells. Where a rule needs a cell that is not decided, the result is `need`, and
a certificate has to split the cell or decide the bound that is asked for. Nothing here is a second
semantics: `SymSound` proves that a decided result is what `eval` gives.

Operators with a rule for unknown cells come first. All others are computed by `V11Core.apply` once
their operands are known, and are `need` before that.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

def bool (b : Bool) : Sv := .val (.bool b)

/-- A Boolean that is known. -/
def Sv.truth (c : Cube) (s : Sv) : Sx Bool :=
  match s.known c with
  | some (.bool b) => .ok b
  | some _ => .need .stuck
  | none => undecided c [s]

/-- Compute an operator whose operands are known. -/
def gen (c : Cube) (o : Op) (ss : List Sv) : Sr :=
  match knowns c ss with
  | some vs => lift ((apply o vs).bind fun v => .ok (.val v))
  | none => undecided c ss

/-! ## Sets of known elements

Union, difference, membership and equality of two sets work on one bit for each known element, so an
unknown set need not be split into its values. The elements must ascend, which is computed. -/

def aBool : V → Bool
  | .bool _ => true
  | _ => false

/-- The cell holds a Boolean, so the bit is its value. -/
def Bit.boolean (c : Cube) : Bit → Bool
  | .lit _ => true
  | .cell i => match nth c.doms i with
    | some (.fin vs) => vs.all aBool
    | some (.mark ..) => true
    | _ => false
  | .any _ => false

/-- The term of a bit that is `boolean`. -/
def Bit.sv : Bit → Sv
  | .lit b => .val (.bool b)
  | .cell i => .cell i
  | .any _ => .val (.bool false)

/-- Ask for the first cell of the bit that is not known. -/
def Bit.ask {α} (c : Cube) (g : Bit) : Sx α :=
  match g.free c with
  | some i => .need (.split i)
  | none => .need .stuck

/-- A list of known elements, each with its bit. -/
def Sv.bits (c : Cube) (s : Sv) : Option (List Bit × List V) :=
  match s.head c with
  | .pick gs xs => match knowns c xs with
    | some us => some (gs.map (Bit.now c), us)
    | none => none
  | s => match s.known c with
    | some (.list vs) => some (vs.map fun _ => .lit true, vs)
    | _ => none

def ascends : List V → Bool
  | a :: b :: vs => match V.cmp a b with
    | .lt => ascends (b :: vs)
    | _ => false
  | _ => true

/-- The bit of one element. -/
def bitOf (u : V) : List Bit → List V → Bit
  | g :: gs, w :: ws => if u.same w then g else bitOf u gs ws
  | _, _ => .lit false

/-- The elements of a set, both parts ascending, and all of its possible elements. -/
def Sv.setOf (c : Cube) (s : Sv) : Option (List Bit × List V) :=
  match s.bits c with
  | some (gs, us) => if ascends us then some (gs, us) else none
  | none => none

def Bit.or (c : Cube) : Bit → Bit → Sx Bit
  | .lit true, _ | _, .lit true => .ok (.lit true)
  | .lit false, b => .ok b
  | a, .lit false => .ok a
  | .cell i, .cell j => if Nat.beq i j then .ok (.cell i) else undecided c [.cell i]
  | .any is, _ | _, .any is => Bit.ask c (.any is)

def Bit.butNot (c : Cube) : Bit → Bit → Sx Bit
  | .lit false, _ | _, .lit true => .ok (.lit false)
  | a, .lit false => .ok a
  | .lit true, .cell j => undecided c [.cell j]
  | .cell i, .cell j => if Nat.beq i j then .ok (.lit false) else undecided c [.cell j]
  | .any is, _ | _, .any is => Bit.ask c (.any is)

def Bit.and (c : Cube) : Bit → Bit → Sx Bit
  | .lit false, _ | _, .lit false => .ok (.lit false)
  | .lit true, b => .ok b
  | a, .lit true => .ok a
  | .cell i, .cell j =>
    if Nat.beq i j then .ok (.cell i)
    else if (Bit.cell i).boolean c && (Bit.cell j).boolean c then
      (c.le (Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (.const 1)).bind fun
        | true => .ok (.lit false)
        | false => .ok (.lit true)
    else undecided c [.cell i]
  | .any is, _ | _, .any is => Bit.ask c (.any is)

def Bit.disjoint (c : Cube) : Bit → Bit → Sx Bool
  | .lit false, _ | _, .lit false => .ok true
  | .lit true, .lit true => .ok false
  | .lit true, .cell j => undecided c [.cell j]
  | .cell i, .lit true => undecided c [.cell i]
  | .cell i, .cell j =>
    if Nat.beq i j then undecided c [.cell i]
    else if (Bit.cell i).boolean c && (Bit.cell j).boolean c then
      c.le (Atom.add ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩) (.const 1)
    else undecided c [.cell i]
  | .any is, _ => Bit.ask c (.any is)
  | _, .any is => Bit.ask c (.any is)

def Bit.le (c : Cube) : Bit → Bit → Sx Bool
  | .lit false, _ | _, .lit true => .ok true
  | .lit true, .lit false => .ok false
  | .lit true, .cell j => undecided c [.cell j]
  | .cell i, .lit false => undecided c [.cell i]
  | .cell i, .cell j =>
    if Nat.beq i j then .ok true
    else if (Bit.cell i).boolean c && (Bit.cell j).boolean c then
      c.le ⟨0, [(1, i)]⟩ ⟨0, [(1, j)]⟩
    else undecided c [.cell i]
  | .any is, _ => Bit.ask c (.any is)
  | _, .any is => Bit.ask c (.any is)

def Bit.eq (c : Cube) : Bit → Bit → Sx Bool
  | .lit a, .lit b => .ok (match a, b with | true, true | false, false => true | _, _ => false)
  | .cell i, .cell j => if Nat.beq i j then .ok true else undecided c [.cell i]
  | .cell i, _ | _, .cell i => undecided c [.cell i]
  | .any is, _ => Bit.ask c (.any is)
  | _, .any is => Bit.ask c (.any is)

def bitsBy (f : V → Sx Bit) : List V → Sx (List Bit)
  | [] => .ok []
  | u :: us => (f u).bind fun b => (bitsBy f us).bind fun bs => .ok (b :: bs)

/-- Of two lists of possible elements the one that has all of both. -/
def covering (us ws : List V) : Option (List V) :=
  if ws.all (mem · us) then some us else if us.all (mem · ws) then some ws else none

/-- A set over the possible elements of both, whose bits are a function of theirs. -/
def bitwise (c : Cube) (o : Op) (f : Bit → Bit → Sx Bit) : List Sv → Sr
  | [a, b] => match knowns c [a, b], a.setOf c, b.setOf c with
    | none, some (gs, us), some (hs, ws) => match covering us ws with
      | some vs => (bitsBy (fun u => f (bitOf u gs us) (bitOf u hs ws)) vs).bind fun bs =>
          .ok (.pick bs (vs.map .val))
      | none => gen c o [a, b]
    | _, _, _ => gen c o [a, b]
  | ss => gen c o ss

/-- One known difference decides, wherever it is. -/
def allBits (f : V → Sx Bool) : List V → Sx Bool
  | [] => .ok true
  | u :: us => match f u with
    | .ok true => allBits f us
    | .ok false => .ok false
    | .fault => .need .stuck
    | .need w => match allBits f us with
      | .ok false => .ok false
      | _ => .need w

/-! ## Equality -/

/-- Pairwise equality. One known difference decides, wherever it is. -/
def zipSame (f : Sv → Sv → Sx Bool) : List Sv → List Sv → Sx Bool
  | [], [] => .ok true
  | a :: as, b :: bs => match f a b with
    | .ok true => zipSame f as bs
    | .ok false => .ok false
    | .fault => .need .stuck
    | .need w => match zipSame f as bs with
      | .ok false => .ok false
      | _ => .need w
  | _, _ => .ok false

def Cube.sameForm (c : Cube) (a b : Sv) : Sx Bool :=
  match a.form c, b.form c with
  | some x, some y => (c.le x y).bind fun
    | true => c.le y x
    | false => .ok false
  | _, _ => undecided c [a, b]

def Cube.cellIs (c : Cube) (i : Nat) (w : V) : Sx Bool :=
  match nth c.doms i with
  | some (.fin vs) => if mem w vs then .need (.split ((c.markOf i [w]).getD i)) else .ok false
  | _ => c.sameForm (.cell i) (.val w)

def Sv.isPick : Sv → Bool
  | .pick .. => true
  | _ => false

def Cube.sameSet (c : Cube) (a b : Sv) : Sx Bool :=
  if a.isPick || b.isPick then match a.setOf c, b.setOf c with
    | some (gs, us), some (hs, ws) => match covering us ws with
      | some vs => allBits (fun u => (bitOf u gs us).eq c (bitOf u hs ws)) vs
      | none => undecided c [a, b]
    | _, _ => undecided c [a, b]
  else c.sameForm a b

deriving instance DecidableEq for Bit

/-- The two lists keep the same positions, even when it is not yet known
which positions those are. Identical selectors agree on every assignment.
This avoids two domain lookups per shared cell, and also covers a disjunction
of cells for which no individual bit has been decided. -/
def sameBits (c : Cube) : List Bit → List Bit → Bool
  | [], [] => true
  | g :: gs, h :: hs =>
    if g = h then sameBits c gs hs else
    match (g.now c).eq c (h.now c) with
    | .ok true => sameBits c gs hs
    | _ => false
  | _, _ => false

/-- Sufficient for equality. A difference need not matter if the slot is absent. -/
def sameSlots (c : Cube) (eq : Sv → Sv → Sx Bool) : Sv → Sv → Bool
  | .pick gs xs, .pick hs ys => sameBits c gs hs && (zipSame eq xs ys matches .ok true)
  | _, _ => false

def Cube.same (c : Cube) : Nat → Sv → Sv → Sx Bool
  | 0, _, _ => .need .stuck
  | n + 1, a, b => match a.head c, b.head c with
    | .val v, .val w => .ok (v.same w)
    | .cell i, .val w => c.cellIs i w
    | .val v, .cell j => c.cellIs j v
    | .cell i, .cell j => if Nat.beq i j then .ok true else c.sameForm (.cell i) (.cell j)
    | a, b => match a.fields c, b.fields c with
      | some (t, as), some (u, bs) => if Nat.beq t u then zipSame (c.same n) as bs else .ok false
      | _, _ => match a.elems c, b.elems c with
        | some as, some bs => zipSame (c.same n) as bs
        | _, _ => if sameSlots c (c.same n) a b then .ok true else c.sameSet a b

/-- Values are not nested deeper than their types. -/
def sameDepth : Nat := 64

/-! ## Operators -/

def sNot (c : Cube) : List Sv → Sr
  | [a] => (a.truth c).bind fun b => .ok (bool !b)
  | ss => gen c .not ss

def sEq (c : Cube) : List Sv → Sr
  | [a, b] => (c.same sameDepth a b).bind fun x => .ok (bool x)
  | ss => gen c .eq ss

def sNe (c : Cube) : List Sv → Sr
  | [a, b] => (c.same sameDepth a b).bind fun x => .ok (bool !x)
  | ss => gen c .ne ss

/-- The product, if one factor is known. -/
def times (a b : Atom) : Option Atom :=
  match a.ts, b.ts with
  | [], _ => some (b.scale a.k)
  | _, [] => some (a.scale b.k)
  | _, _ => none

def linear : Arith → Atom → Atom → Option Atom
  | .add, a, b => some (a.add b)
  | .sub, a, b => some (a.sub b)
  | .mul, a, b => times a b
  | _, _, _ => none

/-- The form has a cell whose values are not listed, so nothing takes it value by value. -/
def Cube.wide (c : Cube) (a : Atom) : Bool :=
  a.ts.any fun t => match nth c.doms t.2 with | some .int => true | _ => false

/-- `z` is the quotient of `x` by `d`, rounded down: `d * z ≤ x ≤ d * z + (d - 1)`. -/
def Cube.isQuot (c : Cube) (x : Atom) (d : Int) (z : Atom) : Bool :=
  c.entails ((z.scale d).sub x) && c.entails (x.sub ((z.scale d).add (.const (d - 1))))

/-- A cell for the quotient by `d` of a form that differs from `x` by a constant, moved by that constant. A cell of
`x` itself is none: with `d = 2` its upper bound looks like one. The facts only say which cells to try. -/
def quotIn (x : Atom) (d : Int) : List Atom → Option Atom
  | [] => none
  | f :: fs => match (x.add f).ts with
    | [(b, i)] => if isZero (b - d) && x.ts.all (fun t => !Nat.beq t.2 i) then some ⟨(x.add f).k / d, [(1, i)]⟩ else quotIn x d fs
    | _ => quotIn x d fs

/-- The quotient of a linear form, rounded down. A form that crosses one multiple more than its cell is asked on
which side it is. A form below the divisor needs no cell. -/
def Cube.quot (c : Cube) (x : Atom) (d : Int) : Option (Sx Atom) :=
  match quotIn x d c.facts with
  | some z => some (if c.isQuot x d z then .ok z else
      if c.isQuot x d (z.add (.const 1)) then .ok (z.add (.const 1)) else
        .need (.ask (x.sub ((z.scale d).add (.const (d - 1))))))
  | none => if c.isQuot x d (.const 0) then some (.ok (.const 0)) else
      if c.wide x then some (.need (.quot d x)) else none

/-- What division gives from a quotient `z`, at the overflow checks of `arith`. -/
def sDivide (c : Cube) (o : Arith) (s : Bool) (w : Nat) (x z : Atom) (d : Int) (other : Sr) : Sr :=
  match o with
  | .div => c.fit s w z
  | .rem => (c.fit s w z).bind fun _ => c.fit s w (x.sub (z.scale d))
  | .intRem => c.fit s w (x.sub (z.scale d))
  | _ => other

/-- Division and remainder by a positive constant truncate toward zero. Below zero, negate the
quotient of the magnitude. Both negations are on mathematical forms, even for the least signed
input. Only the operations in the source have width checks. -/
def sQuot (c : Cube) (o : Arith) (s : Bool) (w : Nat) (x y : Atom) (other : Sr) : Sr :=
  match y.ts, x.ts with
  | [], _ :: _ => if ile 1 y.k then match c.quot x y.k with
      | some z => (c.le (.const 0) x).bind fun
        | true => z.bind fun z => sDivide c o s w x z y.k other
        | false => match c.quot (x.scale (-1)) y.k with
          | some magnitude => magnitude.bind fun q => sDivide c o s w x (q.scale (-1)) y.k other
          | none => other
      | none => other
    else other
  | _, _ => other

def sArith (c : Cube) (o : Arith) (s : Bool) (w : Nat) : List Sv → Sr
  | [a, b] => match a.form c, b.form c with
    | some x, some y => match linear o x y with
      | some z => c.fit s w z
      | none => sQuot c o s w x y (gen c (.arith o s w) [a, b])
    | _, _ => gen c (.arith o s w) [a, b]
  | ss => gen c (.arith o s w) ss

/-- Read the low bits as a signed or unsigned word. -/
def sBits (c : Cube) (s : Bool) (w : Nat) (z q : Atom) : Sr :=
  let m := Int.ofNat (2 ^ w)
  let r := z.sub (q.scale m)
  if s then
    (c.le (.const (Int.ofNat (2 ^ (w - 1)))) r).bind fun high =>
      .ok (if high then r.sub (.const m) else r).term
  else .ok r.term

/-- Split a carry or borrow at the word boundary. Keeping the result linear in
the original cells lets a second wrap use it without a quotient of a quotient.
Larger products can use the same quotient cells as division. -/
def sWrap (c : Cube) (s : Bool) (w : Nat) (z : Atom) (other : Sr) : Sr :=
  let m := Int.ofNat (2 ^ w)
  if c.isQuot z m (.const (-1)) then sBits c s w z (.const (-1))
  else if c.isQuot z m (.const 1) then sBits c s w z (.const 1)
  else match c.lt z (.const 0), c.lt z (.const m) with
  | .need a, _ | _, .need a => .need a
  | _, _ => match c.quot z m with
    | none => other
    | some qs => qs.bind (sBits c s w z)

def sWrapping (c : Cube) (o : Arith) (s : Bool) (w : Nat) : List Sv → Sr
  | [a, b] => match a.form c, b.form c with
    | some x, some y => match linear o x y with
      | some z => sWrap c s w z (gen c (.wrapping o s w) [a, b])
      | none => gen c (.wrapping o s w) [a, b]
    | _, _ => gen c (.wrapping o s w) [a, b]
  | ss => gen c (.wrapping o s w) ss

/-- Only the two bounds can change which linear expression represents a saturated result. -/
def sClamp (c : Cube) (s : Bool) (w : Nat) (z : Atom) : Sr :=
  (c.lt z (.const (lowest s w))).bind fun
    | true => .ok (.val (.int (lowest s w)))
    | false => (c.lt (.const (highest s w)) z).bind fun
      | true => .ok (.val (.int (highest s w)))
      | false => .ok z.term

def sSaturating (c : Cube) (o : Arith) (s : Bool) (w : Nat) : List Sv → Sr
  | [a, b] => match a.form c, b.form c with
    | some x, some y => match linear o x y with
      | some z => sClamp c s w z
      | none => gen c (.saturating o s w) [a, b]
    | _, _ => gen c (.saturating o s w) [a, b]
  | ss => gen c (.saturating o s w) ss

def sNeg (c : Cube) (s : Bool) (w : Nat) : List Sv → Sr
  | [a] => match a.form c with
    | some x => c.fit s w (x.scale (-1))
    | none => gen c (.neg s w) [a]
  | ss => gen c (.neg s w) ss

def sCast (c : Cube) (s : Bool) (w : Nat) : List Sv → Sr
  | [a] => match a.form c with
    | some x => c.fit s w x
    | none => gen c (.cast s w) [a]
  | ss => gen c (.cast s w) ss

def Cube.rel (c : Cube) (o : Rel) (a b : Atom) : Sx Bool :=
  match o with
  | .lt => c.lt a b
  | .le => c.le a b
  | .gt => c.lt b a
  | .ge => c.le b a

def sRel (c : Cube) (o : Rel) : List Sv → Sr
  | [a, b] => match a.form c, b.form c with
    | some x, some y => (c.rel o x y).bind fun r => .ok (bool r)
    | _, _ => gen c (.rel o) [a, b]
  | ss => gen c (.rel o) ss

/-- `total`, with its overflow check at each partial sum. -/
def sTotal (c : Cube) (acc : Atom) : List Sv → Sr
  | [] => .ok acc.term
  | s :: ss => match s.form c with
    | some x => (c.fit true 64 (acc.add x)).bind fun _ => sTotal c (acc.add x) ss
    | none => undecided c [s]

def sSum (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some [] => .ok (.val (.int 0))
    | some ss => sTotal c (.const 0) ss
    | none => gen c .sum [a]
  | ss => gen c .sum ss

/-- How many elements a `pick` has: one for each bit that is set. -/
def countBits (c : Cube) : List Bit → List Sv → Option Atom
  | g :: gs, _ :: xs => match countBits c gs xs with
    | some a => match g.now c with
      | .lit true => some (a.add (.const 1))
      | .lit false => some a
      | .cell i => if (Bit.cell i).boolean c then some (a.add ⟨0, [(1, i)]⟩) else none
      | .any _ => none
    | none => none
  | _, _ => some (.const 0)

def sLen (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => .ok (.val (.int (Int.ofNat ss.length)))
    | none => match a.head c with
      | .pick gs xs => match countBits c gs xs with
        | some n => .ok n.term
        | none => gen c .len [a]
      | _ => gen c .len [a]
  | ss => gen c .len ss

/-- One of these elements is there. -/
def anyThere (c : Cube) : List Bit → List Sv → Bool
  | g :: gs, _ :: xs => (match g.known c with | some true => true | _ => false) || anyThere c gs xs
  | _, _ => false

def sIsEmpty (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => .ok (bool ss.isEmpty)
    | none => match a.head c with
      | .pick gs xs =>
        if anyThere c gs xs then .ok (bool false)
        else match countBits c gs xs with
          | some n => match c.le n (.const 0) with
            | .ok b => .ok (bool b)
            | _ => gen c .isEmpty [a]
          | none => gen c .isEmpty [a]
      | _ => gen c .isEmpty [a]
  | ss => gen c .isEmpty ss

/-- One known equal element decides, and so do differences from all of them. -/
def anySame (f : Sv → Sx Bool) : List Sv → Sx Bool
  | [] => .ok false
  | s :: ss => match f s with
    | .ok true => .ok true
    | .ok false => anySame f ss
    | .fault => .need .stuck
    | .need w => match anySame f ss with
      | .ok true => .ok true
      | _ => .need w

/-- Whether a cell holds one of some known values. -/
def Sv.memberOf (c : Cube) (x a : Sv) : Option Sv :=
  match x.head c with
  | .cell i => match a.known c with
    | some (.list vs) => c.member i vs
    | _ => none
  | _ => none

/-- For a single membership query, check the full ordered key list but
resolve only the bit of the requested key. -/
def Sv.memberBit (c : Cube) (u : V) (s : Sv) : Option Bit :=
  match s.head c with
  | .pick gs xs => do
    let us ← knowns c xs
    guard (ascends us)
    return (bitOf u gs us).now c
  | _ => (s.setOf c).map fun (gs, us) => bitOf u gs us

private theorem bitOf_now (c : Cube) (u : V) : ∀ gs us,
    (bitOf u gs us).now c = bitOf u (gs.map (Bit.now c)) us
  | [], _ | _ :: _, [] => rfl
  | g :: gs, w :: ws => by
    simp only [List.map_cons, bitOf]
    split
    · rfl
    · exact bitOf_now c u gs ws

theorem memberBit_eq (c : Cube) (u : V) (s : Sv) :
    s.memberBit c u = (s.setOf c).map fun (gs, us) => bitOf u gs us := by
  unfold Sv.memberBit
  split
  · rename_i gs xs e
    simp only [Sv.setOf, Sv.bits, e]
    cases knowns c xs with
    | none => rfl
    | some us =>
      cases h : ascends us <;> simp [guard, h, bitOf_now]
  · rfl

def sMem (c : Cube) : List Sv → Sr
  | [x, a] => match x.memberOf c a with
    | some s => .ok s
    | none => match a.elems c with
      | some ss => (anySame (c.same sameDepth x) ss).bind fun b => .ok (bool b)
      | none => match (x.known c).bind (fun u => a.memberBit c u) with
        | some (.any is) => Bit.ask c (.any is)
        | some b => if b.boolean c then .ok b.sv else gen c .mem [x, a]
        | none => gen c .mem [x, a]
  | ss => gen c .mem ss

/-! ### Elements that may be there

A list with a bit for each element that it can have. A set of unknown cells becomes such a list over the
values that the cells can have, with one mark for each cell and value. -/

abbrev Item := Bit × Sv

def Sv.items (c : Cube) (s : Sv) : Option (List Item) :=
  match s.elems c with
  | some ss => some (ss.map fun s => (.lit true, s))
  | none => match s.head c with
    | .pick gs xs => some ((gs.map (Bit.now c)).zip xs)
    | _ => none

def Sv.itemsScan (c : Cube) (s : Sv) : Option (List Item) :=
  match s.head c with
  | .pick gs xs => some (listed c gs xs)
  | _ => (s.elems c).map fun ss => ss.map fun s => (.lit true, s)

@[csimp] theorem items_scan : @Sv.items = @Sv.itemsScan := by
  funext c s
  simp only [Sv.items, Sv.itemsScan, Sv.elems, listed_eq]
  cases s.head c with
  | pick gs xs => cases h : picked c gs xs <;> simp only [h]
  | val v => cases v <;> rfl
  | _ => rfl

def itemsSv (xs : List Item) : Sv :=
  if xs.all fun x => (match x.1 with | .lit true => true | _ => false) then .list (xs.map (·.2)) else
    .pick (xs.map (·.1)) (xs.map (·.2))

/-- The values that a term can have, if they are listed. -/
def Sv.range (c : Cube) (s : Sv) : Option (List V) :=
  match s.known c with
  | some v => some [v]
  | none => match s.head c with
    | .cell i => match nth c.doms i with
      | some (.fin vs) => some vs
      | _ => none
    | _ => none

def ranges (c : Cube) : List Item → Option (List V)
  | [] => some []
  | x :: xs => match x.2.range c, ranges c xs with
    | some us, some vs => some (us ++ vs)
    | _, _ => none

/-- Whether this item is there and is `u`. -/
def itemIs (c : Cube) (u : V) (x : Item) : Sx Bit :=
  match x.1 with
  | .lit false => .ok (.lit false)
  | g => match x.2.known c with
    | some v => .ok (if u.same v then g else .lit false)
    | none => match x.2.head c with
      | .cell i => match nth c.doms i with
        | some (.fin vs) => if mem u vs then match g, c.markOf i [u] with
            | .lit true, some n => .ok (.cell n)
            | .lit true, none => .need (.mark i [u])
            | g, _ => Bit.ask c g
          else .ok (.lit false)
        | _ => .need .stuck
      | _ => .need .stuck

def Bit.cells : Bit → List Nat
  | .lit _ => []
  | .cell i => [i]
  | .any is => is

def Bit.join : Bit → Bit → Bit
  | .lit true, _ | _, .lit true => .lit true
  | .lit false, b => b
  | a, .lit false => a
  | a, b => .any (a.cells ++ b.cells)

/-- Whether one of the items is there and is `u`. -/
def someIs (c : Cube) (u : V) : List Item → Sx Bit
  | [] => .ok (.lit false)
  | x :: xs => (itemIs c u x).bind fun a => (someIs c u xs).bind fun b => .ok (a.join b)

/-- Order integer keys by asking only for the bounds needed for this comparison. -/
def intOrder (c : Cube) (s t : Sv) : Sx Ordering :=
  match s.form c, t.form c with
  | some x, some y => (c.lt x y).bind fun
    | true => .ok .lt
    | false => (c.le x y).bind fun
      | true => .ok .eq
      | false => .ok .gt
  | _, _ => undecided c [s, t]

/-- Lexicographic order. A later field matters only after equality of the prefix. -/
def orderFields (cmp : Sv → Sv → Sx Ordering) : List Sv → List Sv → Sx Ordering
  | [], [] => .ok .eq
  | [], _ :: _ => .ok .lt
  | _ :: _, [] => .ok .gt
  | a :: as, b :: bs => (cmp a b).bind fun
    | .eq => orderFields cmp as bs
    | o => .ok o

/-- Compare set members in the canonical order, even when a record
contains an integer determined only by the bounds in this branch. -/
def memberOrder (c : Cube) : Nat → Sv → Sv → Sx Ordering
  | 0, _, _ => .need .stuck
  | n + 1, s, t => match s.known c, t.known c with
    | some a, some b => .ok (V.cmp a b)
    | _, _ => match s.fields c, t.fields c with
      | some (i, xs), some (j, ys) => match ncmp i j with
        | .eq => orderFields (memberOrder c n) xs ys
        | o => .ok o
      | _, _ => intOrder c s t

def sInsert (c : Cube) (s : Sv) : List Sv → Sx (List Sv)
  | [] => .ok [s]
  | t :: ts => (memberOrder c sameDepth s t).bind fun
    | .lt => .ok (s :: t :: ts)
    | .eq => .ok (t :: ts)
    | .gt => (sInsert c s ts).bind fun rest => .ok (t :: rest)

def sOrdered (c : Cube) : List Sv → Sx (List Sv)
  | [] => .ok []
  | s :: ss => (sOrdered c ss).bind (sInsert c s)

/-- Prefer shared membership bits. When both lists are exposed but some keys
are symbolic, canonicalize their concatenation just as for a comprehension. -/
def sUnion (c : Cube) (ss : List Sv) : Sr :=
  match bitwise c .union (Bit.or c) ss with
  | .need .stuck => match ss with
    | [a, b] => match a.elems c, b.elems c with
      | some xs, some ys => (sOrdered c (xs ++ ys)).bind fun zs => .ok (.list zs)
      | _, _ => .need .stuck
    | _ => .need .stuck
  | r => r

def sToSet (c : Cube) : List Sv → Sr
  | [a] => match a.known c, a.setOf c, a.items c with
    | none, some (gs, us), _ => .ok (.pick gs (us.map .val))
    | none, none, some xs => match ranges c xs with
      | some vs =>
        let us := toSet vs
        (bitsBy (fun u => someIs c u xs) us).bind fun bs => .ok (.pick bs (us.map .val))
      | none => match a.elems c with
        | some ss => (sOrdered c ss).bind fun ys => .ok (.list ys)
        | none => gen c .toSet [a]
    | _, _, _ => gen c .toSet [a]
  | ss => gen c .toSet ss

/-- Removing elements only filters the left operand. Compare against the right operand
without fixing the membership bits of the elements that remain. -/
def withoutItems (c : Cube) (ys : List Sv) : List Item → Sx (List Item)
  | [] => .ok []
  | x :: xs => (anySame (c.same sameDepth x.2) ys).bind fun remove =>
      (withoutItems c ys xs).bind fun rest => .ok (if remove then rest else x :: rest)

/-- Keep elements present on the right, preserving order and membership bits. -/
def withinItems (c : Cube) (ys : List Sv) : List Item → Sx (List Item)
  | [] => .ok []
  | x :: xs => (anySame (c.same sameDepth x.2) ys).bind fun keep =>
      (withinItems c ys xs).bind fun rest => .ok (if keep then x :: rest else rest)

/-- Intersection over ascending bit-sets only needs elements possible in both,
without requiring one universe to cover the other. -/
def sInter (c : Cube) : List Sv → Sr
  | [a, b] => match knowns c [a, b], a.setOf c, b.setOf c with
    | none, some (gs, us), some (hs, ws) =>
      let vs := us.filter (mem · ws)
      (bitsBy (fun u => (bitOf u gs us).and c (bitOf u hs ws)) vs).bind fun bs =>
        .ok (.pick bs (vs.map .val))
    | _, _, _ => match b.setOf c, b.elems c, a.items c with
      | none, some ys, some xs => (withinItems c ys xs).bind fun rest => .ok (itemsSv rest)
      | _, _, _ => gen c .inter [a, b]
  | ss => gen c .inter ss

/-- One known failure decides over symbolic items, wherever it is. -/
def allItems (f : Item → Sx Bool) : List Item → Sx Bool
  | [] => .ok true
  | x :: xs => match f x with
    | .ok true => allItems f xs
    | .ok false => .ok false
    | .fault => .need .stuck
    | .need w => match allItems f xs with
      | .ok false => .ok false
      | _ => .need w

/-- Whether a symbolic item is absent or equal to some element of `ys`. -/
def itemIn (c : Cube) (ys : List Sv) (x : Item) : Sx Bool :=
  match x.1.known c with
  | some false => .ok true
  | some true => anySame (c.same sameDepth x.2) ys
  | none => match anySame (c.same sameDepth x.2) ys with
    | .ok true => .ok true
    | _ => x.1.ask c

/-- Whether a symbolic item is absent or unequal to every element of `ys`. -/
def itemDisjoint (c : Cube) (ys : List Sv) (x : Item) : Sx Bool :=
  match x.1.known c with
  | some false => .ok true
  | some true => (anySame (c.same sameDepth x.2) ys).bind fun hit => .ok (!hit)
  | none => match anySame (c.same sameDepth x.2) ys with
    | .ok false => .ok true
    | _ => x.1.ask c

/-- Whether two sets have no element in common. One shared element decides. -/
def sDisjoint (c : Cube) (a b : Sv) : Sx Bool :=
  match a.setOf c, b.setOf c with
  | some (gs, us), some (hs, ws) =>
    allBits (fun u => (bitOf u gs us).disjoint c (bitOf u hs ws)) (us.filter (mem · ws))
  | _, _ => match b.elems c, a.items c with
    | some ys, some xs => allItems (itemDisjoint c ys) xs
    | _, _ => undecided c [a, b]

def sSubset (c : Cube) : List Sv → Sr
  | [a, b] => match knowns c [a, b], a.setOf c, b.setOf c with
    | none, some (gs, us), some (hs, ws) =>
      (allBits (fun u => (bitOf u gs us).le c (bitOf u hs ws)) us).bind fun r => .ok (bool r)
    | _, _, _ => match b.elems c, a.items c with
      | some ys, some xs => (allItems (itemIn c ys) xs).bind fun r => .ok (bool r)
      | _, _ => gen c .subset [a, b]
  | ss => gen c .subset ss

def sDiff (c : Cube) : List Sv → Sr
  | [a, b] => match b.setOf c, b.elems c, a.items c with
    | none, some ys, some xs => (withoutItems c ys xs).bind fun rest => .ok (itemsSv rest)
    | _, _, _ => bitwise c .diff (Bit.butNot c) [a, b]
  | ss => bitwise c .diff (Bit.butNot c) ss

/-! ### Maps -/

/-- The key and the value of a map entry. -/
def entry (c : Cube) (s : Sv) : Option (V × Sv) :=
  match s.fields c with
  | some (_, [k, v]) => match k.known c with
    | some k => some (k, v)
    | none => none
  | _ => none

/-- Concrete keys of any type use the canonical order. For an integer key
such as a remainder, the cube can determine its slot without fixing its inputs. -/
def keyOrder (c : Cube) (k u : Sv) : Sx Ordering :=
  match k.known c, u.known c with
  | some a, some b => .ok (V.cmp a b)
  | _, _ => if (frees c [k, u]).isSome then undecided c [k, u] else intOrder c k u

def sFind (c : Cube) (k : Sv) : List Sv → Sx (Option Sv)
  | [] => .ok none
  | s :: ss => match s.fields c with
    | some (_, [u, v]) => (keyOrder c k u).bind fun
      | .eq => .ok (some v)
      | _ => sFind c k ss
    | _ => undecided c [s]

/-- A literal key and a row with a literal key already have both values
needed for comparison. Resume the ordinary lookup at the first other row. -/
private def findLiteral (c : Cube) (a : V) : List Sv → Sx (Option Sv)
  | .con _ [.val b, v] :: ss => match V.cmp a b with
    | .eq => .ok (some v)
    | _ => findLiteral c a ss
  | ss => sFind c (.val a) ss

private def findRows (c : Cube) : Sv → List Sv → Sx (Option Sv)
  | .val a => findLiteral c a
  | k => sFind c k

@[csimp] theorem sFind_rows : @sFind = @findRows := by
  funext c k rows
  cases k with
  | val a =>
    change sFind c (.val a) rows = findLiteral c a rows
    induction rows with
    | nil => rfl
    | cons s ss ih =>
      cases s with
      | con t args =>
        match args with
        | [u, v] =>
          cases u with
          | val b =>
            simp only [findLiteral, sFind, Sv.fields, Sv.head, keyOrder, Sv.known, Sx.bind, ih] <;>
              cases V.cmp a b <;> rfl
          | _ => rfl
        | [] => rfl
        | [u] | u :: _ :: _ :: _ => cases u <;> rfl
      | _ => rfl
  | _ => rfl

def sGet (c : Cube) : List Sv → Sr
  | [a, k] => match a.elems c with
    | some ss => (sFind c k ss).bind fun
      | some v => .ok v
      | none => .fault
    | none => gen c .get [a, k]
  | ss => gen c .get ss

def sHasKey (c : Cube) : List Sv → Sr
  | [a, k] => match a.elems c with
    | some ss => (sFind c k ss).bind fun r => .ok (bool r.isSome)
    | none => gen c .hasKey [a, k]
  | ss => gen c .hasKey ss

/-- Keep the existing key on replacement so a concrete map domain stays concrete. -/
def sPutIn (c : Cube) (k v : Sv) : List Sv → Sx (List Sv)
  | [] => .ok [.con 0 [k, v]]
  | s :: ss => match s.fields c with
    | some (_, [u, _]) => (keyOrder c k u).bind fun
      | .lt => .ok (.con 0 [k, v] :: s :: ss)
      | .eq => .ok (.con 0 [u, v] :: ss)
      | .gt => (sPutIn c k v ss).bind fun ss => .ok (s :: ss)
    | _ => undecided c [s]

/-- Every possible row starts strictly after the inserted key. -/
def rowsAfter (c : Cube) (k : V) : List Item → Bool
  | [] => true
  | x :: xs => match entry c x.2 with
    | some (u, _) => decide (V.cmp k u = .lt) && rowsAfter c k xs
    | none => false

/-- Update a known slot without deciding which other slots are present.
If the slot was absent, the suffix check justifies insertion at this position. -/
def putSlot (c : Cube) (k : V) (v : Sv) : List Item → Option (List Item)
  | [] => none
  | x :: xs => match entry c x.2 with
    | none => none
    | some (u, _) => match V.cmp k u with
      | .lt => none
      | .gt => (putSlot c k v xs).map (x :: ·)
      | .eq => if rowsAfter c k xs then some ((.lit true, .con 0 [.val k, v]) :: xs) else none

def sPut (c : Cube) : List Sv → Sr
  | [a, k, v] => match a.elems c with
    | some ss => (sPutIn c k v ss).bind fun ss => .ok (.list ss)
    | none => match a.items c, k.known c with
      | some xs, some key => match putSlot c key v xs with
        | some ys => .ok (itemsSv ys)
        | none => gen c .put [a, k, v]
      | _, _ => gen c .put [a, k, v]
  | ss => gen c .put ss

def sKeysOf (c : Cube) : List Sv → Sx (List Sv)
  | [] => .ok []
  | s :: ss => match entry c s with
    | some (k, _) => (sKeysOf c ss).bind fun ks => .ok (.val k :: ks)
    | none => undecided c [s]

def sRemoveItems (c : Cube) (k : Sv) : List Item → Sx (List Item)
  | [] => .ok []
  | x :: xs => match x.2.fields c with
    | some (_, [u, _]) => (c.same sameDepth k u).bind fun hit =>
        (sRemoveItems c k xs).bind fun rest => .ok (if hit then rest else x :: rest)
    | some _ => (sRemoveItems c k xs).bind fun rest => .ok (x :: rest)
    | none => undecided c [x.2]

def sRemove (c : Cube) : List Sv → Sr
  | [a, k] => match a.items c with
    | some xs => (sRemoveItems c k xs).bind fun rest => .ok (itemsSv rest)
    | none => gen c .remove [a, k]
  | ss => gen c .remove ss

def sKeys (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => (sKeysOf c ss).bind fun ks => .ok (.list ks)
    | none => gen c .keys [a]
  | ss => gen c .keys ss

/-! ### Sequences and fields -/

def sSetNth (v : Sv) : List Sv → Nat → Option (List Sv)
  | [], _ => none
  | x :: xs, i => match i with
    | 0 => some (v :: xs)
    | j + 1 => match sSetNth v xs j with
      | some ys => some (x :: ys)
      | none => none

/-- The element at a place that is not negative. It asks of each place in turn whether this is the one. -/
def sWalk (c : Cube) (a : Atom) : List Sv → Sr
  | [] => .fault
  | s :: ss => (c.le a (.const 0)).bind fun
    | true => .ok s
    | false => sWalk c (a.sub (.const 1)) ss

/-- A place given by a linear form. -/
def sPlace (c : Cube) (ss : List Sv) (i : Sv) (other : Sr) : Sr :=
  match i.form c with
  | some a => if c.wide a then (c.le (.const 0) a).bind fun
      | true => sWalk c a ss
      | false => .fault
    else other
  | none => other

/-- Locate a cut in [lo, lo + n]. Both ends are valid, even on the empty sequence. -/
def sCut (c : Cube) (a : Atom) (lo : Nat) : Nat → Sx Nat
  | 0 => .ok lo
  | n + 1 => (c.le a (.const lo)).bind fun
    | true => .ok lo
    | false => sCut c a (lo + 1) n

/-- Check the half-open bounds before locating the cuts. The elements can stay symbolic. -/
def sSlice (c : Cube) : List Sv → Sr
  | [s, a, b] => match s.elems c, a.form c, b.form c with
    | some ss, some x, some y =>
      (c.lt x (.const 0)).bind fun neg =>
      (c.lt y x).bind fun backwards =>
      (c.lt (.const ss.length) y).bind fun past =>
        if neg || backwards || past then .fault else
        (sCut c x 0 ss.length).bind fun i =>
        (sCut c y i (ss.length - i)).bind fun j =>
          .ok (.list ((ss.take j).drop i))
    | _, _, _ => gen c .slice [s, a, b]
  | ss => gen c .slice ss

def sAt (c : Cube) : List Sv → Sr
  | [a, i] => match a.elems c, i.known c with
    | some ss, some (.int i) => if isNeg i then .fault else match nth ss i.toNat with
      | some s => .ok s
      | none => .fault
    | some ss, none => sPlace c ss i (gen c .at [a, i])
    | _, _ => gen c .at [a, i]
  | ss => gen c .at ss

def sSetAt (c : Cube) : List Sv → Sr
  | [a, i, v] => match a.elems c, i.known c with
    | some ss, some (.int i) => if isNeg i then .fault else match sSetNth v ss i.toNat with
      | some ss => .ok (.list ss)
      | none => .fault
    | _, _ => gen c .setAt [a, i, v]
  | ss => gen c .setAt ss

def sPush (c : Cube) : List Sv → Sr
  | [a, x] => match a.elems c with
    | some ss => .ok (.list (ss ++ [x]))
    | none => gen c .push [a, x]
  | ss => gen c .push ss

def sHead (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some (s :: _) => .ok s
    | some [] => .fault
    | none => gen c .head [a]
  | ss => gen c .head ss

def sMax (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => match ss.getLast? with
      | some s => .ok s
      | none => .fault
    | none => gen c .max [a]
  | ss => gen c .max ss

def sTail (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some (_ :: ss) => .ok (.list ss)
    | some [] => .fault
    | none => gen c .tail [a]
  | ss => gen c .tail ss

def sConcat (c : Cube) : List Sv → Sr
  | [a, b] => match a.elems c, b.elems c with
    | some xs, some ys => .ok (.list (xs ++ ys))
    | _, _ => gen c .concat [a, b]
  | ss => gen c .concat ss

def sProj (c : Cube) (i : Nat) : List Sv → Sr
  | [a] => match a.fields c with
    | some (_, ss) => match nth ss i with
      | some s => .ok s
      | none => .need .stuck
    | none => gen c (.proj i) [a]
  | ss => gen c (.proj i) ss

/-- The entries of a map from the last to the first, as `buildMap` puts them. A key that comes again is a fault. -/
def sBuild (c : Cube) : List Sv → Sx (List Sv)
  | [] => .ok []
  | s :: ss => match entry c s with
    | some (k, v) => (sBuild c ss).bind fun m => (sFind c (.val k) m).bind fun
      | some _ => .fault
      | none => sPutIn c (.val k) v m
    | none => undecided c [s]

/-- With known entries the canonical operator does it. -/
def sToMap (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => match knowns c ss with
      | some _ => gen c .toMap [a]
      | none => (sBuild c ss).bind fun m => .ok (.list m)
    | none => gen c .toMap [a]
  | ss => gen c .toMap ss

def sapply (c : Cube) (o : Op) : List Sv → Sr :=
  match o with
  | .not => sNot c
  | .eq => sEq c
  | .ne => sNe c
  | .arith o s w => sArith c o s w
  | .wrapping o s w => sWrapping c o s w
  | .saturating o s w => sSaturating c o s w
  | .neg s w => sNeg c s w
  | .cast s w => sCast c s w
  | .rel o => sRel c o
  | .sum => sSum c
  | .len => sLen c
  | .isEmpty => sIsEmpty c
  | .mem => sMem c
  | .union => sUnion c
  | .inter => sInter c
  | .diff => sDiff c
  | .subset => sSubset c
  | .min => sHead c
  | .max => sMax c
  | .get => sGet c
  | .hasKey => sHasKey c
  | .put => sPut c
  | .remove => sRemove c
  | .keys => sKeys c
  | .at => sAt c
  | .slice => sSlice c
  | .setAt => sSetAt c
  | .push => sPush c
  | .head => sHead c
  | .tail => sTail c
  | .concat => sConcat c
  | .proj i => sProj c i
  | .toSet => sToSet c
  | .toMap => sToMap c
  | o => gen c o

/-! ## Patterns -/

abbrev Bound := Sx (Option (List Sv))

def sFields (f : Pat → Sv → List Sv → Bound) : List Pat → List Sv → List Sv → Bound
  | [], [], env => .ok (some env)
  | p :: ps, s :: ss, env => (f p s env).bind fun
    | some env => sFields f ps ss env
    | none => .ok none
  | _, _, _ => .ok none

def sFirst (f : Pat → Bound) : List Pat → Bound
  | [] => .ok none
  | p :: ps => (f p).bind fun
    | some env => .ok (some env)
    | none => sFirst f ps

def sMatches (c : Cube) : Nat → Pat → Sv → List Sv → Bound
  | 0, _, _, _ => .need .stuck
  | n + 1, p, s, env => match p with
    | .wild => .ok (some env)
    | .bind => .ok (some (s :: env))
    | .lit w => (c.same sameDepth (.val w) s).bind fun
      | true => .ok (some env)
      | false => .ok none
    | .con i ps => match s.fields c with
      | some (j, ss) => if Nat.beq i j then sFields (sMatches c n) ps ss env else .ok none
      | none => undecided c [s]
    | .or ps => sFirst (fun p => sMatches c n p s env) ps

/-! ## Stored and ranged values -/

def allS {α} (f : α → Sx Bool) : List α → Sx Bool
  | [] => .ok true
  | x :: xs => match f x with
    | .ok true => allS f xs
    | r => r

def holds : Res Bool → Bool
  | .ok true => true
  | _ => false

/-- A check of a value. It is computed for a known value, and for a cell if every value in its
domain passes. Otherwise `rest` looks inside. -/
def byDomain (c : Cube) (f : V → Res Bool) (s : Sv) (rest : Sx Bool) : Sx Bool :=
  match s.head c with
  | .val v => lift (f v)
  | .cell i => match nth c.doms i with
    | some (.fin vs) => if vs.all fun v => holds (f v) then .ok true else .need (.split i)
    | _ => rest
  | _ => rest

/-- A check of a list that may be a `pick`: enough that every possible element passes. -/
def someS (c : Cube) (s : Sv) (r : List Sv → Sx Bool) : Sx Bool :=
  match s.head c with
  | .pick _ xs => match r xs with
    | .ok true => .ok true
    | _ => undecided c [s]
  | _ => undecided c [s]

/-- `natural`: a negative number in a `Nat` is a fault. -/
def sNatural (defs : Defs) (c : Cube) : Nat → Ty → Sv → Sx Bool
  | 0, _, _ => .need .stuck
  | n + 1, t, s => byDomain c (natural defs (n + 1) t) s <| match t with
    | .nat => match s.form c with
      | some a => (c.le (.const 0) a).bind fun
        | true => .ok true
        | false => .fault
      | none => undecided c [s]
    | .opt t => match s.fields c with
      | some (_, ss) => allS (sNatural defs c n t) ss
      | none => undecided c [s]
    | .res t e => match s.fields c with
      | some (i, ss) => allS (sNatural defs c n (if Nat.beq i 0 then t else e)) ss
      | none => undecided c [s]
    | .tuple ts => match s.fields c with
      | some (_, ss) => allS (fun (t, s) => sNatural defs c n t s) (ts.zip ss)
      | none => undecided c [s]
    | .set t | .seq t => match s.elems c with
      | some ss => allS (sNatural defs c n t) ss
      | none => someS c s (allS (sNatural defs c n t))
    | .map k v => match s.elems c with
      | some ss => allS (sNatural defs c n (.tuple [k, v])) ss
      | none => undecided c [s]
    | _ => .ok true

/-- `within`: the range check of a declared type. -/
def sWithin (defs : Defs) (c : Cube) : Nat → Ty → Sv → Sx Bool
  | 0, _, _ => .need .stuck
  | n + 1, t, s => match t with
    | .never => .ok true
    | t => byDomain c (within defs (n + 1) t) s <| match t with
      | .range a b => match s.form c with
        | some x => (c.le (.const a) x).bind fun
          | true => c.le x (.const b)
          | false => .ok false
        | none => undecided c [s]
      | .data d => match s.fields c with
        | some (i, ss) => match (nth defs d).bind (nth · i) with
          | some ts => if Nat.beq ts.length ss.length then
              allS (fun (t, s) => sWithin defs c n t s) (ts.zip ss) else .need .stuck
          | none => .need .stuck
        | none => undecided c [s]
      | .opt t => match s.fields c with
        | some (_, ss) => allS (sWithin defs c n t) ss
        | none => undecided c [s]
      | .res t e => match s.fields c with
        | some (i, ss) => allS (sWithin defs c n (if Nat.beq i 0 then t else e)) ss
        | none => undecided c [s]
      | .tuple ts => match s.fields c with
        | some (_, ss) => if Nat.beq ts.length ss.length then
            allS (fun (t, s) => sWithin defs c n t s) (ts.zip ss) else .need .stuck
        | none => undecided c [s]
      | .set t | .seq t => match s.elems c with
        | some ss => allS (sWithin defs c n t) ss
        | none => someS c s (allS (sWithin defs c n t))
      | .map k v => match s.elems c with
        | some ss => allS (sWithin defs c n (.tuple [k, v])) ss
        | none => someS c s (allS (sWithin defs c n (.tuple [k, v])))
      | .int | .nat | .bits _ _ | .char | .float _ => match s.form c with
        | some _ => .ok true
        | none => undecided c [s]
      | _ => undecided c [s]

/-! ## Evaluation -/

def sEvals (f : Core → Sr) : List Core → Sx (List Sv)
  | [] => .ok []
  | e :: es => (f e).bind fun s => (sEvals f es).bind fun ss => .ok (s :: ss)

def sElements (c : Cube) (r : Sr) : Sx (List Sv) :=
  r.bind fun s => match s.elems c with
    | some ss => .ok ss
    | none => undecided c [s]

def sQuant (c : Cube) (all : Bool) (f : Sv → Sr) : List Sv → Sr
  | [] => .ok (bool all)
  | s :: ss => (f s).bind fun r => (r.truth c).bind fun b =>
    match all, b with
    | true, true | false, false => sQuant c all f ss
    | _, _ => .ok (bool b)

def sChoose (c : Cube) (f : Sv → Sr) : List Sv → Sr
  | [] => .fault
  | s :: ss => (f s).bind fun r => (r.truth c).bind fun
    | true => .ok s
    | false => sChoose c f ss

/-- What the body gives in each case of a cell, if that is known in all of them. -/
def rows (f : Cube → Sr) : List (V × Cube) → Option (List (V × List V))
  | [] => some []
  | (v, d) :: ds => match sElements d (f d), rows f ds with
    | .ok ss, some rs => match knowns d ss with
      | some us => some ((v, us) :: rs)
      | none => none
    | _, _ => none

/-- The bit that says whether cell `i` holds a value for which `f` is true. -/
def Cube.bitFor (c : Cube) (i : Nat) (f : V → Bool) : Option Bit :=
  match nth c.doms i with
  | some (.mark ..) => if f (.bool true) && !f (.bool false) then some (.cell i) else none
  | some (.fin us) => match c.markOf i (us.filter f) with
    | some n => some (.cell n)
    -- A Boolean cell can serve as its own mark when the filter tests the bit itself.
    | none => if us.all (fun u => aBool u && beqBool (isYes u) (f u)) then some (.cell i) else none
  | _ => none

/-- A body that gives one element or none, as a cell decides. -/
def sTable (c : Cube) (f : Cube → Sr) (i : Nat) : Sx (List Item) :=
  match c.casesOf i with
  | some ds => match rows f ds with
    | some rs => match rs.findSome? (·.2.head?) with
      | some u => if rs.all fun r => (match r.2 with | [] => true | [w] => w.same u | _ => false) then
          let vs := (rs.filter fun r => !r.2.isEmpty).map (·.1)
          match c.bitFor i (mem · vs) with
          | some b => .ok [(b, .val u)]
          | none => .need (.mark i vs)
        else .need (.split i)
      | none => .ok []
    | none => .need (.split i)
  | none => .need (.split i)

/-- A term as a bit, if it is one. -/
def Sv.bit (c : Cube) (s : Sv) : Option Bit :=
  match s.known c with
  | some (.bool b) => some (.lit b)
  | some _ => none
  | none => match s.head c with
    | .cell i => if (Bit.cell i).boolean c then some (.cell i) else none
    | _ => none

/-- The body of a comprehension with a condition: whether it holds, as a bit, and what the body then gives. This
evaluates the condition once, where `sTable` evaluates the body in every case. -/
def sTest (c : Cube) (ev : List Sv → Core → Sr) (env : List Sv) : Core → Option (Bit × List Sv)
  | .ite g a (.lit (.list [])) => match ev env g with
    | .ok s => match s.bit c with
      | some (.lit false) => some (.lit false, [])
      | some b => match sElements c (ev env a) with
        | .ok ss => some (b, ss)
        | _ => none
      | none => none
    | _ => none
  | _ => none

/-- What the body gives for an element that is there if its bit is set. -/
def sOpen (c : Cube) (f : Cube → Sr) (g : Bit) : Sx (List Item) :=
  match g with
  | .lit false => .ok []
  | .lit true => match sElements c (f c) with
    | .ok xs => .ok (xs.map fun x => (.lit true, x))
    | .fault => .fault
    | .need (.split i) => sTable c f i
    | .need w => .need w
  | g => match sElements c (f c) with
    | .ok xs => .ok (xs.map fun x => (g, x))
    | .fault => Bit.ask c g
    | .need w => .need w

/-- The same, where `q` says what `sTest` made of the body. -/
def sRow (c : Cube) (f : Cube → Sr) (q : Option (Bit × List Sv)) (g : Bit) : Sx (List Item) :=
  match q with
  | none => sOpen c f g
  | some (b, ss) => match g, b with
    | .lit false, _ | _, .lit false => .ok []
    | .lit true, b => .ok (ss.map fun s => (b, s))
    | g, .lit true => .ok (ss.map fun s => (g, s))
    | g, _ => sOpen c f g

def sGather (c : Cube) (f : Cube → Sv → Sr) (t : Sv → Option (Bit × List Sv)) : List Item → Sx (List Item)
  | [] => .ok []
  | x :: xs => (sRow c (fun d => f d x.2) (t x.2) x.1).bind fun a => (sGather c f t xs).bind fun b => .ok (a ++ b)

/-- A definitely absent item contributes nothing, whatever the test says.
Skip it before evaluating the comprehension's condition. -/
private def gatherPresent (c : Cube) (f : Cube → Sv → Sr) (t : Sv → Option (Bit × List Sv)) :
    List Item → Sx (List Item)
  | [] => .ok []
  | (.lit false, _) :: xs => gatherPresent c f t xs
  | (g, s) :: xs => (sRow c (fun d => f d s) (t s) g).bind fun a =>
    (gatherPresent c f t xs).bind fun b => .ok (a ++ b)

@[csimp] theorem sGather_present : @sGather = @gatherPresent := by
  funext c f t xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sGather, ih]
    obtain ⟨g, s⟩ := x
    cases g with
    | lit b =>
      cases b with
      | true => rfl
      | false =>
        have skip (q : Option (Bit × List Sv)) : sRow c (fun d => f d s) q (.lit false) = .ok [] := by
          match q with
          | none | some (_, _) => rfl
        simp only [gatherPresent, skip]
        cases gatherPresent c f t xs <;> rfl
    | _ => rfl

def sItems (c : Cube) (r : Sr) : Sx (List Item) :=
  r.bind fun s => match s.items c with
    | some xs => .ok xs
    | none => undecided c [s]

def sSelect {β} (c : Cube) (ev : List Sv → Core → Sr) (s : Sv) (env : List Sv) :
    List (Pat × Option Core × β) → Sx (Option (List Sv × β))
  | [] => .ok none
  | (p, g, b) :: rest => (sMatches c patDepth p s env).bind fun
    | none => sSelect c ev s env rest
    | some env' => match g with
      | none => .ok (some (env', b))
      | some g => (ev env' g).bind fun r => (r.truth c).bind fun
        | true => .ok (some (env', b))
        | false => sSelect c ev s env rest

def sFrame : List Sv → List Sv → List Sv
  | [], env => env
  | s :: ss, env => sFrame ss (s :: env)

/-- `Run`, for `enabled`. -/
inductive Srun where
  | done (states : List Sv) (fault : Bool)
  | need (w : Want)

def Srun.join : Srun → Srun → Srun
  | .need w, _ => .need w
  | .done _ _, .need w => .need w
  | .done a f, .done b f' => .done (a ++ b) (f || f')

def sRuns {α} (f : α → Srun) : List α → Srun
  | [] => .done [] false
  | x :: xs => (f x).join (sRuns f xs)

def Srun.after {α} (r : Sx α) (k : α → Srun) : Srun :=
  match r with
  | .ok a => k a
  | .fault => .done [] true
  | .need w => .need w

structure Sinterp where
  ev : List Sv → Core → Sr
  rn : List Sv → Act → Srun
  /-- `sTest` at this fuel. -/
  test : List Sv → Core → Option (Bit × List Sv)

@[inline] def sIte {α} (c : Cube) (r : Sr) (yes no : Unit → α) (fault : α) (need : Want → α) : α :=
  match r.bind (Sv.truth c) with
  | .ok true => yes ()
  | .ok false => no ()
  | .fault => fault
  | .need w => need w

def sLocal (env : List Sv) (i : Nat) : Sr :=
  match nth env i with
  | some s => .ok s
  | none => .need .stuck

def sCall (p : Prog) (ev : List Sv → Core → Sr) (env : List Sv) (f : Nat) (args : List Core) : Sr :=
  (sEvals (ev env) args).bind fun ss => match nth p.funcs f with
    | some b => ev (sFrame ss []) b
    | none => .need .stuck

def sMatch (c : Cube) (ev : List Sv → Core → Sr) (env : List Sv) (e : Core)
    (arms : List (Pat × Option Core × Core)) : Sr :=
  (ev env e).bind fun s => (sSelect c ev s env arms).bind fun
    | some (env', b) => ev env' b
    | none => .need .stuck

def sEnabled : Srun → Sr
  | .done ss false => .ok (bool !ss.isEmpty)
  | .done _ true => .need .stuck
  | .need w => .need w

/-- A function of its own, since the kernel instantiates every branch of `sevStep` each time that it unfolds it. -/
def sCollect (c : Cube) (I : Sinterp) (J : Cube → List Sv → Core → Sr) (env : List Sv) (d b : Core) : Sr :=
  (sItems c (I.ev env d)).bind fun ss =>
    (sGather c (fun d s => J d (s :: env) b) (fun s => I.test (s :: env) b) ss).bind fun xs => .ok (itemsSv xs)

/-- `n` integers from `z` on. -/
def intsFrom : Int → Nat → List Int
  | _, 0 => []
  | z, n + 1 => z :: intsFrom (z + 1) n

def sInside (c : Cube) (x y : Atom) (z : Int) : Sx Bool :=
  (c.le x (.const z)).bind fun
    | true => c.le (.const z) y
    | false => .ok false

/-- One integer of such a quantifier: `here` says that it is in the range, `one` is what the body gives for it. -/
def sTried (all : Bool) (here one : Sx Bool) (later : Sr) : Sr :=
  match one with
  | .ok b => if b == all then later else here.bind fun _ => .ok (bool b)
  | .fault => here.bind fun _ => .fault
  | .need w => .need w

/-- A quantifier over the integers from `x` to `y`, where these are among the given ones. Whether an integer is
between them matters only if the body decides there, so the ends can stay unknown. -/
def sSpanned (c : Cube) (all : Bool) (f : Sv → Sr) (x y : Atom) : List Int → Sr
  | [] => .ok (bool all)
  | z :: zs => match sInside c x y z with
    | .ok false => sSpanned c all f x y zs
    | r => sTried all r ((f (.val (.int z))).bind (Sv.truth c)) (sSpanned c all f x y zs)

/-- The most integers that such a quantifier tries. -/
def spanMost : Nat := 64

def sSpan (c : Cube) (all : Bool) (f : Sv → Sr) (x y : Atom) (w : Want) : Sr :=
  let u := x.scale (-1)
  match c.overTerms u.ts, c.overTerms y.ts with
  | some h, some k =>
    let lo := -(u.k + h)
    let n := (y.k + k + 1 - lo).toNat
    if Nat.ble n spanMost then sSpanned c all f x y (intsFrom lo n) else .need w
  | _, _ => .need w

/-- The first and the last integer of a range with an unknown end. The tuple evaluates its parts as the range does. -/
def sEnds (c : Cube) (ev : List Sv → Core → Sr) (env : List Sv) : Core → Option (Atom × Atom)
  | .op (.range inclusive) args => match ev env (.con 0 args) with
    | .ok (.con _ [a, b]) => match a.form c, b.form c with
      | some x, some y => if c.wide x || c.wide y then
          some (x, if inclusive then y else y.sub (.const 1)) else none
      | _, _ => none
    | _ => none
  | _ => none

/-- Every subsequence also satisfies an `all` that holds for every possible
element, or an `exists` that fails for all of them. A fault or a witness
may be in an absent slot, so keep the original question in every other case. -/
def sPickQuant (c : Cube) (all : Bool) (f : Sv → Sr) (w : Want) : Sr → Sr
  | .ok (.pick _ xs) => match sQuant c all f xs with
    | .ok (.val (.bool b)) => if b = all then .ok (bool all) else .need w
    | _ => .need w
  | _ => .need w

def sOver (c : Cube) (all : Bool) (ev : List Sv → Core → Sr) (env : List Sv) (d b : Core) : Sr :=
  let dom := ev env d
  match sElements c dom with
  | .ok ss => sQuant c all (fun s => ev (s :: env) b) ss
  | .fault => .fault
  | .need w => match sEnds c ev env d with
    | some (x, y) => sSpan c all (fun s => ev (s :: env) b) x y w
    | none => sPickQuant c all (fun s => ev (s :: env) b) w dom

/-- Compare the elements before set construction. Equal elements count once either way.
The caller has already evaluated the entire comprehension, including any faults. -/
def sLeast (c : Cube) : List Sv → Sr
  | [] => .fault
  | [s] => .ok s
  | s :: t :: ss => (sLeast c (t :: ss)).bind fun best =>
    match s.form c, best.form c with
    | some x, some y => (c.lt x y).bind fun b => .ok (if b then s else best)
    | _, _ => undecided c [s, best]

/-- Dual of `sLeast` for `.max`: only the maximum needs to be known. -/
def sGreatest (c : Cube) : List Sv → Sr
  | [] => .fault
  | [s] => .ok s
  | s :: t :: ss => (sGreatest c (t :: ss)).bind fun best =>
    match s.form c, best.form c with
    | some x, some y => (c.lt y x).bind fun b => .ok (if b then s else best)
    | _, _ => undecided c [s, best]

def applyArgs (c : Cube) (ev : Core → Sr) (o : Op) (args : List Core) : Sr :=
  (sEvals ev args).bind (sapply c o)

/-- Pass one or two evaluated arguments straight to the operator. Avoid
wrapping the list and each of its suffixes in a symbolic result. -/
@[inline] private def applyFew (c : Cube) (ev : Core → Sr) (o : Op) : List Core → Sr
  | [a] => match ev a with
    | .ok x => sapply c o [x]
    | r => r
  | [a, b] => match ev a with
    | .ok x => match ev b with
      | .ok y => sapply c o [x, y]
      | r => r
    | r => r
  | args => (sEvals ev args).bind (sapply c o)

@[csimp] theorem applyArgs_few : @applyArgs = @applyFew := by
  funext c ev o args
  match args with
  | [] => rfl
  | [a] => simp only [applyArgs, applyFew, sEvals]; cases ev a <;> rfl
  | [a, b] =>
    simp only [applyArgs, applyFew, sEvals]
    cases ev a <;> cases ev b <;> rfl
  | _ :: _ :: _ :: _ => rfl

/-- When constructing the set needs a decision, evaluate its arguments at the same fuel via a tuple,
as in `sEnds`. Only the extremum, or whether an intersection is empty, needs to be known. -/
def sOperator (c : Cube) (ev : Core → Sr) (o : Op) (args : List Core) : Sr :=
  match applyArgs c ev o args with
  | .need w => match o, args with
    | .min, [.op .toSet es] => match ev (.con 0 es) with
      | .ok (.con _ [s]) => match s.elems c with
        | some ss => sLeast c ss
        | none => .need w
      | _ => .need w
    | .max, [.op .toSet es] => match ev (.con 0 es) with
      | .ok (.con _ [s]) => match s.elems c with
        | some ss => sGreatest c ss
        | none => .need w
      | _ => .need w
    | .isEmpty, [.op .inter [a, b]] => match ev (.con 0 [a, b]) with
      | .ok (.con _ [sa, sb]) => (sDisjoint c sa sb).bind fun r => .ok (bool r)
      | _ => .need w
    | .eq, [.op .inter [a, b], .lit (.list [])] | .eq, [.lit (.list []), .op .inter [a, b]] =>
      match ev (.lit (.list [])), ev (.con 0 [a, b]) with
      | .ok (.val (.list [])), .ok (.con _ [sa, sb]) => (sDisjoint c sa sb).bind fun r => .ok (bool r)
      | _, _ => .need w
    | .ne, [.op .inter [a, b], .lit (.list [])] | .ne, [.lit (.list []), .op .inter [a, b]] =>
      match ev (.lit (.list [])), ev (.con 0 [a, b]) with
      | .ok (.val (.list [])), .ok (.con _ [sa, sb]) => (sDisjoint c sa sb).bind fun r => .ok (bool (!r))
      | _, _ => .need w
    | _, _ => .need w
  | r => r

/-- `J` evaluates at the same fuel in other cubes, for the cases of a cell. -/
def sevStep (p : Prog) (c : Cube) (I : Sinterp) (J : Cube → List Sv → Core → Sr) (env : List Sv) : Core → Sr
  | .lit v => .ok (.val v)
  | .var i => sLocal env i
  | .op o args => sOperator c (I.ev env) o args
  | .con i args => (sEvals (I.ev env) args).bind fun ss => .ok (.con i ss)
  | .list args => (sEvals (I.ev env) args).bind fun ss => .ok (.list ss)
  | .ite b t e => sIte c (I.ev env b) (fun _ => I.ev env t) (fun _ => I.ev env e) .fault .need
  | .let_ a b => (I.ev env a).bind fun s => I.ev (s :: env) b
  | .call f args => sCall p I.ev env f args
  | .all d b => sOver c true I.ev env d b
  | .exists_ d b => sOver c false I.ev env d b
  | .choose d b => (sElements c (I.ev env d)).bind (sChoose c fun s => I.ev (s :: env) b)
  | .collect d b => sCollect c I J env d b
  | .match_ e arms => sMatch c I.ev env e arms
  | .store t e => (I.ev env e).bind fun s =>
      (sNatural p.defs c typeDepth t s).bind fun _ => .ok s
  | .enabled a => sEnabled (I.rn env a)
  | .unused => .need .stuck

def sRnCall (p : Prog) (I : Sinterp) (env : List Sv) (f : Nat) (args : List Core) : Srun :=
  Srun.after (sEvals (I.ev env) args) fun ss => match nth p.acts f with
    | some b => I.rn (sFrame ss []) b
    | none => .need .stuck

def sRnBind (rn : List Sv → Act → Srun) (env : List Sv) (b : Act) : Srun → Srun
  | .need w => .need w
  | .done ss f => Srun.join (.done [] f) (sRuns (fun s => rn (s :: env) b) ss)

def sRnMatch (c : Cube) (I : Sinterp) (env : List Sv) (part : Bool) (e : Core)
    (arms : List (Pat × Option Core × Act)) : Srun :=
  Srun.after (I.ev env e) fun s => Srun.after (sSelect c I.ev s env arms) fun
    | some (env', b) => I.rn env' b
    | none => if part then .done [] false else .need .stuck

def srnStep (p : Prog) (c : Cube) (I : Sinterp) (env : List Sv) : Act → Srun
  | .ret e => Srun.after (I.ev env e) fun s => .done [s] false
  | .require b a => sIte c (I.ev env b) (fun _ => I.rn env a) (fun _ => .done [] false)
      (.done [] true) .need
  | .let_ e a => Srun.after (I.ev env e) fun s => I.rn (s :: env) a
  | .ite b t e => sIte c (I.ev env b) (fun _ => I.rn env t) (fun _ => I.rn env e) (.done [] true) .need
  | .any d a => Srun.after (sElements c (I.ev env d)) (sRuns fun s => I.rn (s :: env) a)
  | .arms as => sRuns (I.rn env) as
  | .call f args => sRnCall p I env f args
  | .bind a b => sRnBind I.rn env b (I.rn env a)
  | .match_ part e arms => sRnMatch c I env part e arms
  | .unused => .need .stuck

def sinterp (p : Prog) (c : Cube) (fuel : Nat) : Sinterp :=
  match fuel with
  | 0 => ⟨fun _ _ => .need .stuck, fun _ _ => .need .stuck, fun _ _ => none⟩
  -- Written out, so that compiled code makes a level only when it gets there.
  | n + 1 => ⟨fun env e => sevStep p c (sinterp p c n) (fun d => (sinterp p d n).ev) env e,
      fun env a => srnStep p c (sinterp p c n) env a, fun env e => sTest c (sinterp p c n).ev env e⟩

def sev (p : Prog) (c : Cube) (n : Nat) : List Sv → Core → Sr := (sinterp p c n).ev

/-- Compiled expression evaluation recurs directly. After the fuel check,
literals and variables need no recursive evaluator. An operator needs
only the expression evaluator for this environment. Comprehension
tests reenter the loop at the fuel of the condition. -/
def sevLoop (p : Prog) (c : Cube) : Nat → List Sv → Core → Sr
  | 0, _, _ => .need .stuck
  | n + 1, env, e =>
    match e with
    | .lit v => .ok (.val v)
    | .var i => sLocal env i
    | .op o args => sOperator c (sevLoop p c n env) o args
    | _ =>
      let next : Sinterp := ⟨sevLoop p c n, fun xs a => (sinterp p c n).rn xs a,
        fun xs b => match n with
          | 0 => none
          | k + 1 => sTest c (sevLoop p c k) xs b⟩
      inline (sevStep p c next (fun d => sevLoop p d n) env e)

@[csimp] theorem sev_loop : @sev = @sevLoop := by
  funext p c n
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      funext env e
      rw [sevLoop.eq_def]
      simp only [← ih n (by omega)]
      cases n with
      | zero => cases e <;> rfl
      | succ k =>
        simp only [← ih k (by omega)]
        cases e <;> rfl

end F0.V11.Sym
