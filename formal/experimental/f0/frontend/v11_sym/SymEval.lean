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
    | _ => false

def Bit.sv : Bit → Sv
  | .lit b => .val (.bool b)
  | .cell i => .cell i

/-- A decided bit as a literal. -/
def Bit.now (c : Cube) (g : Bit) : Bit :=
  match g.known c with
  | some b => .lit b
  | none => g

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

def Bit.butNot (c : Cube) : Bit → Bit → Sx Bit
  | .lit false, _ | _, .lit true => .ok (.lit false)
  | a, .lit false => .ok a
  | .lit true, .cell j => undecided c [.cell j]
  | .cell i, .cell j => if Nat.beq i j then .ok (.lit false) else undecided c [.cell j]

def Bit.eq (c : Cube) : Bit → Bit → Sx Bool
  | .lit a, .lit b => .ok (match a, b with | true, true | false, false => true | _, _ => false)
  | .cell i, .cell j => if Nat.beq i j then .ok true else undecided c [.cell i]
  | .cell i, _ | _, .cell i => undecided c [.cell i]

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
  | some (.fin vs) => if mem w vs then .need (.split i) else .ok false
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
        | _, _ => c.sameSet a b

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

def sArith (c : Cube) (o : Arith) (s : Bool) (w : Nat) : List Sv → Sr
  | [a, b] => match a.form c, b.form c with
    | some x, some y => match linear o x y with
      | some z => c.fit s w z
      | none => gen c (.arith o s w) [a, b]
    | _, _ => gen c (.arith o s w) [a, b]
  | ss => gen c (.arith o s w) ss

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

def sLen (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => .ok (.val (.int (Int.ofNat ss.length)))
    | none => gen c .len [a]
  | ss => gen c .len ss

def sIsEmpty (c : Cube) : List Sv → Sr
  | [a] => match a.elems c with
    | some ss => .ok (bool ss.isEmpty)
    | none => gen c .isEmpty [a]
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

def sMem (c : Cube) : List Sv → Sr
  | [x, a] => match a.elems c with
    | some ss => (anySame (c.same sameDepth x) ss).bind fun b => .ok (bool b)
    | none => match x.known c, a.setOf c with
      | some u, some (gs, us) =>
        let b := bitOf u gs us
        if b.boolean c then .ok b.sv else gen c .mem [x, a]
      | _, _ => gen c .mem [x, a]
  | ss => gen c .mem ss

/-! ### Maps with known keys -/

/-- The key and the value of a map entry. -/
def entry (c : Cube) (s : Sv) : Option (V × Sv) :=
  match s.fields c with
  | some (_, [k, v]) => match k.known c with
    | some k => some (k, v)
    | none => none
  | _ => none

def sFind (c : Cube) (k : V) : List Sv → Sx (Option Sv)
  | [] => .ok none
  | s :: ss => match entry c s with
    | some (k', v) => match V.cmp k k' with
      | .eq => .ok (some v)
      | _ => sFind c k ss
    | none => undecided c [s]

def sGet (c : Cube) : List Sv → Sr
  | [a, k] => match a.elems c, k.known c with
    | some ss, some k => (sFind c k ss).bind fun
      | some v => .ok v
      | none => .fault
    | _, _ => gen c .get [a, k]
  | ss => gen c .get ss

def sHasKey (c : Cube) : List Sv → Sr
  | [a, k] => match a.elems c, k.known c with
    | some ss, some k => (sFind c k ss).bind fun r => .ok (bool r.isSome)
    | _, _ => gen c .hasKey [a, k]
  | ss => gen c .hasKey ss

def sPutIn (c : Cube) (k : V) (v : Sv) : List Sv → Sx (List Sv)
  | [] => .ok [.con 0 [.val k, v]]
  | s :: ss => match entry c s with
    | some (k', _) => match V.cmp k k' with
      | .lt => .ok (.con 0 [.val k, v] :: s :: ss)
      | .eq => .ok (.con 0 [.val k, v] :: ss)
      | .gt => (sPutIn c k v ss).bind fun ss => .ok (s :: ss)
    | none => undecided c [s]

def sPut (c : Cube) : List Sv → Sr
  | [a, k, v] => match a.elems c, k.known c with
    | some ss, some k => (sPutIn c k v ss).bind fun ss => .ok (.list ss)
    | _, _ => gen c .put [a, k, v]
  | ss => gen c .put ss

def sKeysOf (c : Cube) : List Sv → Sx (List Sv)
  | [] => .ok []
  | s :: ss => match entry c s with
    | some (k, _) => (sKeysOf c ss).bind fun ks => .ok (.val k :: ks)
    | none => undecided c [s]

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

def sAt (c : Cube) : List Sv → Sr
  | [a, i] => match a.elems c, i.known c with
    | some ss, some (.int i) => if isNeg i then .fault else match nth ss i.toNat with
      | some s => .ok s
      | none => .fault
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

def sapply (c : Cube) (o : Op) : List Sv → Sr :=
  match o with
  | .not => sNot c
  | .eq => sEq c
  | .ne => sNe c
  | .arith o s w => sArith c o s w
  | .neg s w => sNeg c s w
  | .cast s w => sCast c s w
  | .rel o => sRel c o
  | .sum => sSum c
  | .len => sLen c
  | .isEmpty => sIsEmpty c
  | .mem => sMem c
  | .union => bitwise c .union (Bit.or c)
  | .diff => bitwise c .diff (Bit.butNot c)
  | .get => sGet c
  | .hasKey => sHasKey c
  | .put => sPut c
  | .keys => sKeys c
  | .at => sAt c
  | .setAt => sSetAt c
  | .push => sPush c
  | .head => sHead c
  | .tail => sTail c
  | .concat => sConcat c
  | .proj i => sProj c i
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
        | none => undecided c [s]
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

def sGather (c : Cube) (f : Sv → Sr) : List Sv → Sx (List Sv)
  | [] => .ok []
  | s :: ss => (sElements c (f s)).bind fun xs => (sGather c f ss).bind fun ys => .ok (xs ++ ys)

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

def sIte {α} (c : Cube) (r : Sr) (yes no : Unit → α) (fault : α) (need : Want → α) : α :=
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

def sevStep (p : Prog) (c : Cube) (I : Sinterp) (env : List Sv) : Core → Sr
  | .lit v => .ok (.val v)
  | .var i => sLocal env i
  | .op o args => (sEvals (I.ev env) args).bind (sapply c o)
  | .con i args => (sEvals (I.ev env) args).bind fun ss => .ok (.con i ss)
  | .list args => (sEvals (I.ev env) args).bind fun ss => .ok (.list ss)
  | .ite b t e => sIte c (I.ev env b) (fun _ => I.ev env t) (fun _ => I.ev env e) .fault .need
  | .let_ a b => (I.ev env a).bind fun s => I.ev (s :: env) b
  | .call f args => sCall p I.ev env f args
  | .all d b => (sElements c (I.ev env d)).bind (sQuant c true fun s => I.ev (s :: env) b)
  | .exists_ d b => (sElements c (I.ev env d)).bind (sQuant c false fun s => I.ev (s :: env) b)
  | .choose d b => (sElements c (I.ev env d)).bind (sChoose c fun s => I.ev (s :: env) b)
  | .collect d b => (sElements c (I.ev env d)).bind fun ss =>
      (sGather c (fun s => I.ev (s :: env) b) ss).bind fun xs => .ok (.list xs)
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

def sinterp (p : Prog) (c : Cube) : Nat → Sinterp
  | 0 => ⟨fun _ _ => .need .stuck, fun _ _ => .need .stuck⟩
  -- Written out, so that compiled code makes a level only when it gets there.
  | n + 1 => ⟨fun env e => sevStep p c (sinterp p c n) env e, fun env a => srnStep p c (sinterp p c n) env a⟩

def sev (p : Prog) (c : Cube) (n : Nat) : List Sv → Core → Sr := (sinterp p c n).ev

end F0.V11.Sym
