import V11Value
import V11FloatCodec
import SemFrame

/-!
# The typed core and its evaluator

`V11Elab` resolves names and types once, at load. What is left is this small language: locals
are positions, functions are table indices, and a comprehension is `collect`, which
concatenates the lists its body gives, under `toSet`, `toMap` or nothing.

`eval` and `run` recurse on fuel, which lasts for longer than the engine lets a recursion go (`budget`). Exhausted fuel,
a shape the elaborator should have excluded and a set past the engine's own limit are gaps. A gap is never a fault and never
a verdict. Faults are the engine's own errors: overflow, division by zero, a negative `Nat`, a missing key or index,
`min`, `max`, `head`, `tail` and `choose` with nothing to give, and a repeated literal key.
-/

namespace F0.V11
open SourceSem (Res Gap)

inductive Ty where
  /-- The element type of an empty literal. It joins with any type. -/
  | never
  | bool
  | int
  | nat
  | range (lo hi : Int)
  | bits (signed : Bool) (width : Nat)
  | rat
  /-- A character, as its code. -/
  | char
  /-- A string, as constructor zero with a field per Unicode scalar. -/
  | text
  /-- `f8`, `f16`, `f32` or `f64`, by its bits. A value is the key of its bits: see `Ieee.toV`. -/
  | float (width : Nat)
  /-- An atom domain, struct or variant, by position in the declaration table. -/
  | data (decl : Nat)
  | opt (t : Ty)
  /-- `Result`: constructor 0 is `Ok`, 1 is `Err`. -/
  | res (ok err : Ty)
  | tuple (ts : List Ty)
  | set (t : Ty)
  | seq (t : Ty)
  | map (k v : Ty)

instance : Inhabited Ty := ⟨.never⟩

/-- Constructor fields compare lexicographically, including when one is a prefix.
Lists compare by length first, as required for sequences but not strings. -/
def V.ofString (s : String) : V := .con 0 (s.toList.map fun c => .int c.toNat)

inductive Pat where
  | wild
  | bind
  | lit (v : V)
  | con (tag : Nat) (args : List Pat)
  | or (alts : List Pat)

/-- `rem` is for fixed-width values and `intRem` for `Int`: they differ on the lowest value. -/
inductive Arith where | add | sub | mul | div | rem | intRem
inductive Rel where | lt | le | gt | ge

inductive Op where
  | not | eq | ne
  /-- Fixed-width arithmetic. `Int` is the signed 64-bit case. -/
  | arith (o : Arith) (signed : Bool) (width : Nat)
  | wrapping (o : Arith) (signed : Bool) (width : Nat)
  | saturating (o : Arith) (signed : Bool) (width : Nat)
  | neg (signed : Bool) (width : Nat)
  | cast (signed : Bool) (width : Nat)
  | rel (o : Rel)
  | range (inclusive : Bool)
  | len | isEmpty
  | toSet | union | inter | diff | mem | subset | flatten | subsets | min | max | sum
  | closure | reachable
  | toMap | get | put | keys | hasKey | remove | maps
  | at | setAt | push | head | tail | slice | concat
  | proj (i : Nat)
  /-- No program has it and it has no rule. `v11_sym/SymHint.lean` names it. See `float`. -/
  | floatArith (o : Arith)
  | ratNew | ratOf | ratArith (o : Arith) | ratRel (o : Rel) | ratFloor | ratCeil
  /-- An operation of IEEE 754 at a width. `eq` and `ne` above compare values, and so bits. -/
  | float (width : Nat) (o : Ieee.Op)
  | bitAnd (signed : Bool) (width : Nat)
  | bitOr (signed : Bool) (width : Nat)
  | bitXor (signed : Bool) (width : Nat)
  | shl (signed : Bool) (width : Nat)
  | shr (signed : Bool) (width : Nat)
  | wrappingShl (signed : Bool) (width : Nat)
  | wrappingShr (signed : Bool) (width : Nat)
  | textOfChars | textChars

mutual
inductive Core where
  | lit (v : V)
  | var (i : Nat)
  | op (o : Op) (args : List Core)
  | con (tag : Nat) (args : List Core)
  | list (args : List Core)
  | ite (c t e : Core)
  | let_ (value body : Core)
  | call (f : Nat) (args : List Core)
  | all (dom body : Core)
  | exists_ (dom body : Core)
  | choose (dom body : Core)
  | collect (dom body : Core)
  | match_ (e : Core) (arms : List (Pat × Option Core × Core))
  /-- Every `Nat` in the declared type is checked as the value is stored. -/
  | store (t : Ty) (e : Core)
  | enabled (a : Act)
  /-- A table entry that no entry point reaches. -/
  | unused
inductive Act where
  | ret (e : Core)
  | require (c : Core) (a : Act)
  | let_ (value : Core) (a : Act)
  | ite (c : Core) (t e : Act)
  /-- One branch for each element of the set. -/
  | any (dom : Core) (a : Act)
  | arms (as : List Act)
  | call (f : Nat) (args : List Core)
  /-- Each successor of the first action, bound in the second. -/
  | bind (a b : Act)
  /-- A `partial_` match with no matching arm is a disabled branch (`require let`). -/
  | match_ (partial_ : Bool) (e : Core) (arms : List (Pat × Option Core × Act))
  | unused
end

instance : Inhabited Core := ⟨.unused⟩
instance : Inhabited Act := ⟨.unused⟩

/-- Argument types of each constructor of each declaration. -/
abbrev Defs := List (List (List Ty))

structure Prog where
  funcs : List Core
  acts : List Act
  defs : Defs

def bad {α} (why : String) : Res α := .gap (.frame why)

def nth {α} : List α → Nat → Option α
  | [], _ => none
  | x :: xs, i => match i with | 0 => some x | j + 1 => nth xs j

/-! ## Integers -/

def ile (a b : Int) : Bool := match icmp a b with | .gt => false | _ => true
def ilt (a b : Int) : Bool := match icmp a b with | .lt => true | _ => false

def lowest (signed : Bool) (w : Nat) : Int := if signed then -(Int.ofNat (2 ^ (w - 1))) else 0
def highest (signed : Bool) (w : Nat) : Int :=
  Int.ofNat ((if signed then 2 ^ (w - 1) else 2 ^ w) - 1)

/-- Out of range is an overflow. -/
def fit (signed : Bool) (w : Nat) (z : Int) : Res V :=
  if ile (lowest signed w) z && ile z (highest signed w) then .ok (.int z) else .fault

def isZero (z : Int) : Bool := match icmp z 0 with | .eq => true | _ => false

def raw : Arith → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a.tdiv b
  | .rem, a, b | .intRem, a, b => a.tmod b

/-- `/` and `%` round toward zero. The remainder of an `Int` by `-1` is 0, and that of a
fixed-width value needs its quotient to fit. -/
def arith (o : Arith) (s : Bool) (w : Nat) (a b : Int) : Res V :=
  match o with
  | .div => if isZero b then .fault else fit s w (a.tdiv b)
  | .rem => if isZero b then .fault
    else (fit s w (a.tdiv b)).bind fun _ => fit s w (a.tmod b)
  | .intRem => if isZero b then .fault else fit s w (a.tmod b)
  | o => fit s w (raw o a b)

/-- The low bits of the result, read back at the type's sign. -/
def wrap (s : Bool) (w : Nat) (z : Int) : V :=
  let m : Int := Int.ofNat (2 ^ w)
  let r := z % m
  .int (if s && ile (Int.ofNat (2 ^ (w - 1))) r then r - m else r)

private def rawBits (w : Nat) (x : Int) : Nat := (x % (2 ^ w)).toNat

def bitOp (f : Nat → Nat → Nat) (s : Bool) (w : Nat) (a b : Int) : Res V :=
  .ok (wrap s w (Int.ofNat (f (rawBits w a) (rawBits w b))))

/-- Spock checks a shift's count, never the bits shifted out. Division
rounding down extends the sign on a right shift. -/
def bitShift (left wrapping s : Bool) (w : Nat) (a b : Int) : Res V :=
  let count := rawBits w b
  if !wrapping && decide (count ≥ w) then .fault else
    let factor : Int := 2 ^ (count % w)
    .ok (wrap s w (if left then a * factor else a / factor))

/-- The nearest value of the type. -/
def clamp (s : Bool) (w : Nat) (z : Int) : V :=
  .int (if ilt z (lowest s w) then lowest s w else if ilt (highest s w) z then highest s w else z)

def rel (o : Rel) (a b : Int) : Bool :=
  match o with
  | .lt => ilt a b
  | .le => ile a b
  | .gt => ilt b a
  | .ge => ile b a

/-- There is no limit here. The engine goes over a range of `2 ^ 55` numbers without building it, and refuses a longer one. It
builds one of at most `2 ^ 24` (`MAX_ELEMENTS` in `spock_engine/src/rt.rs`), which is a limit of its memory. -/
def rangeSet (a b : Int) (inclusive : Bool) : Res V :=
  .ok (.list ((List.range ((if inclusive then b + 1 else b) - a).toNat).map fun k => .int (a + Int.ofNat k)))

/-- The most elements of a set whose subsets the engine goes over: `subsets_count` in `spock_engine/src/rt.rs`. It
builds the set of them for 20 elements at most (`MAX_SUBSETS_OF`), which is a limit of its memory. Past 54 there is a gap. -/
def mostSubsetsOf : Nat := 54

/-- The most maps that `maps` gives the engine to go over, `2 ^ 55 - 1`: `maps_count` there. It builds the set of them up
to `MAX_ELEMENTS`, `2 ^ 24`. Past this there is a gap. -/
def mostMaps : Nat := 36028797018963967

/-! ## Rationals in lowest terms -/

/-- The tag puts the pair in numeric order under V.cmp. A signed 64-bit numerator
and a positive signed 64-bit denominator keep the shifted quotient nonnegative. -/
def ratTag (n d : Int) : Nat := (2^189 + n * 2^126 / d).toNat

/-- Cross multiplication is the order in Spock. Each strict step spans at least
one unit after scaling since the denominator product is at most 2^126. -/
theorem ratTag_lt {a b c d : Int} (ha : -(2^63) ≤ a)
    (hb : 0 < b) (hbMax : b < 2^63) (hd : 0 < d) (hdMax : d < 2^63)
    (h : a * d < c * b) : ratTag a b < ratTag c d := by
  have floor : -(2^189) ≤ a * 2^126 / b := by
    apply (Int.le_ediv_iff_mul_le hb).mpr
    omega
  have cap : b * d ≤ 2^126 :=
    Int.mul_le_mul (Int.le_of_lt hbMax) (Int.le_of_lt hdMax) (by omega) (by decide)
  have step : a * 2^126 / b + 1 ≤ c * 2^126 / d := by
    apply (Int.le_ediv_iff_mul_le hd).mpr
    apply Int.le_of_mul_le_mul_right _ hb
    have hq := Int.mul_le_mul_of_nonneg_right
      (Int.ediv_mul_le (a * 2^126) (b := b) (by omega)) (show 0 ≤ d by omega)
    have gap := Int.mul_le_mul_of_nonneg_right (show a * d + 1 ≤ c * b by omega)
      (show (0 : Int) ≤ 2^126 by decide)
    simp only [Int.add_mul, Int.one_mul] at gap ⊢
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at hq gap cap ⊢
    omega
  unfold ratTag
  omega

def ratValue (n d : Int) : V := .con (ratTag n d) [.int n, .int d]

def ratMk (n d : Int) : Res V :=
  if isZero d then .fault else
  let (n, d) := if ilt d 0 then (-n, -d) else (n, d)
  let g := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
  let a := n / g
  let b := d / g
  (fit true 64 a).bind fun _ => (fit true 64 b).bind fun _ => .ok (ratValue a b)

def ratArith (o : Arith) (a b c d : Int) : Res V :=
  match o with
  | .add => ratMk (a * d + c * b) (b * d)
  | .sub => ratMk (a * d - c * b) (b * d)
  | .mul => ratMk (a * c) (b * d)
  | .div => ratMk (a * d) (b * c)
  | .rem | .intRem => bad "rational remainder"

/-! ## Floats: `Ieee` on the bits of each value -/

def floatWidth : Nat → Option Ieee.Width
  | 8 => some .f8
  | 16 => some .f16
  | 32 => some .f32
  | 64 => some .f64
  | _ => none

/-- A value as an operand of a kind, if it is one. -/
def floatArg : Ieee.Kind → V → Option Ieee.Val
  | .float w, v => (Ieee.ofV w v).map (.float w)
  | .bits n, .int (.ofNat b) => some (.bits n b)
  | .int, .int z => some (.int z)
  | .bool, .bool b => some (.bool b)
  | _, _ => none

def floatArgs : List Ieee.Kind → List V → Option (List Ieee.Val)
  | [], [] => some []
  | k :: ks, v :: vs => match floatArg k v, floatArgs ks vs with
    | some a, some as => some (a :: as)
    | _, _ => none
  | _, _ => none

def ofFloatVal : Ieee.Val → V
  | .float w b => Ieee.toV w b
  | .bits _ b => .int (.ofNat b)
  | .int z => .int z
  | .bool b => .bool b

/-- An operand of another kind, or that is no value of its kind, is a gap. The one fault is that of
`to_int`, for a float that is not finite or is no `Int`. -/
def floatOp (width : Nat) (o : Ieee.Op) (vs : List V) : Res V :=
  match floatWidth width with
  | none => bad "float width"
  | some w => match floatArgs (o.takes w) vs with
    | none => bad "float operand"
    | some as => match Ieee.eval w o as with
      | .val v => .ok (ofFloatVal v)
      | .fault _ => .fault
      | .gap _ => bad "float operator"

/-! ## Relations: sets of pairs -/

/-- Successors in a relation of any of the nodes. -/
def image (edges nodes : List V) : List V :=
  edges.filterMap fun
    | .con _ [a, b] => if mem a nodes then some b else none
    | _ => none

/-- Add successors until nothing is new. Each round but the last adds a node of the relation. -/
def grow (edges : List V) : Nat → List V → Option (List V)
  | 0, _ => none
  | n + 1, seen =>
    let next := toSet (image edges seen ++ seen)
    if Nat.beq next.length seen.length then some seen else grow edges n next

def reach (edges start : List V) : Res (List V) :=
  match grow edges (edges.length + 2) (toSet start) with
  | some xs => .ok xs
  | none => bad "closure"

/-- The least transitive relation above the given one. It is not made reflexive. -/
def closureOf (edges : List V) : Res V := do
  let froms := toSet (edges.filterMap fun | .con _ [a, _] => some a | _ => none)
  let rows ← SourceSem.mapM' (fun a => do
    let to ← reach edges (image edges [a])
    pure (to.map (pairOf a ·))) froms
  pure (.list rows.flatten)

/-! ## Operators -/

def flat : List V → Option (List V)
  | [] => some []
  | .list xs :: rest => (flat rest).map (xs ++ ·)
  | _ => none

def total : List V → Res V
  | [] => .ok (.int 0)
  | vs => go 0 vs
where
  go (acc : Int) : List V → Res V
    | [] => .ok (.int acc)
    | .int z :: rest => match fit true 64 (acc + z) with
      | .ok (.int s) => go s rest
      | r => r
    | _ => bad "sum"

def buildMap : List V → Res (List V)
  | [] => .ok []
  | .con _ [k, v] :: rest => do
    let m ← buildMap rest
    match find k m with
    | some _ => .fault
    | none => pure (put k v m)
  | _ => bad "map entry"

def setNth (v : V) : List V → Nat → Option (List V)
  | [], _ => none
  | x :: xs, i => match i with | 0 => some (v :: xs) | j + 1 => (setNth v xs j).map (x :: ·)

def isNeg (z : Int) : Bool := ilt z 0

/-! Each operator is a definition of its own, so that the kernel instantiates one small body
per step instead of the whole table. -/

def opNot : List V → Res V
  | [.bool b] => .ok (.bool (!b))
  | _ => bad "operand shape"

def opTwo (f : V → V → Res V) : List V → Res V
  | [a, b] => f a b
  | _ => bad "operand shape"

def opInt (f : Int → Res V) : List V → Res V
  | [.int a] => f a
  | _ => bad "operand shape"

def opInts (f : Int → Int → Res V) : List V → Res V
  | [.int a, .int b] => f a b
  | _ => bad "operand shape"

def opList (f : List V → Res V) : List V → Res V
  | [.list xs] => f xs
  | _ => bad "operand shape"

def opLists (f : List V → List V → Res V) : List V → Res V
  | [.list xs, .list ys] => f xs ys
  | _ => bad "operand shape"

def opListWith (f : List V → V → Res V) : List V → Res V
  | [.list xs, v] => f xs v
  | _ => bad "operand shape"

def opRat (f : Int → Int → Res V) : List V → Res V
  | [.con _ [.int a, .int b]] => f a b
  | _ => bad "operand shape"

def opRats (f : Int → Int → Int → Int → Res V) : List V → Res V
  | [.con _ [.int a, .int b], .con _ [.int c, .int d]] => f a b c d
  | _ => bad "operand shape"

def orFault : Option V → Res V
  | some v => .ok v
  | none => .fault

def opFlatten (xs : List V) : Res V :=
  match flat xs with
  | some ys => .ok (.list (toSet ys))
  | none => bad "flatten"

def opSubsets (xs : List V) : Res V :=
  if Nat.ble xs.length mostSubsetsOf then .ok (.list (subsets xs)) else bad "set budget"

def opToMap (xs : List V) : Res V := (buildMap xs).bind fun m => .ok (.list m)
def opReach (xs ys : List V) : Res V := (reach xs ys).bind fun zs => .ok (.list zs)

def opPut : List V → Res V
  | [.list m, k, v] => .ok (.list (put k v m))
  | _ => bad "operand shape"

def keysOf (m : List V) : List V := m.filterMap fun | .con _ [k, _] => some k | _ => none

def without (m : List V) (k : V) : List V :=
  m.filter fun | .con _ [k', _] => !k.same k' | _ => true

/-- Every table from the keys to the values, in the order of values. -/
def opMaps (ks vs : List V) : Res V :=
  if Nat.ble (vs.length ^ ks.length) mostMaps then
    .ok (.list ((product (ks.map fun k => vs.map (pairOf k ·))).map V.list))
  else bad "set budget"

def opAt (xs : List V) : V → Res V
  | .int i => if isNeg i then .fault else orFault (nth xs i.toNat)
  | _ => bad "operand shape"

def opSetAt : List V → Res V
  | [.list xs, .int i, v] =>
    if isNeg i then .fault else orFault ((setNth v xs i.toNat).map V.list)
  | _ => bad "operand shape"

def opSlice : List V → Res V
  | [.list xs, .int a, .int b] =>
    if isNeg a || ilt b a || ilt (Int.ofNat xs.length) b then .fault
    else .ok (.list ((xs.take b.toNat).drop a.toNat))
  | _ => bad "operand shape"

def opTail : List V → Res V
  | _ :: xs => .ok (.list xs)
  | [] => .fault

def opProj (i : Nat) : List V → Res V
  | [.con _ xs] => match nth xs i with | some v => .ok v | none => bad "field"
  | _ => bad "operand shape"

def apply : Op → List V → Res V
  | .not => opNot
  | .eq => opTwo fun a b => .ok (.bool (a.same b))
  | .ne => opTwo fun a b => .ok (.bool (!a.same b))
  | .arith o s w => opInts (arith o s w)
  | .bitAnd s w => opInts (bitOp (· &&& ·) s w)
  | .bitOr s w => opInts (bitOp (· ||| ·) s w)
  | .bitXor s w => opInts (bitOp (· ^^^ ·) s w)
  | .shl s w => opInts (bitShift true false s w)
  | .shr s w => opInts (bitShift false false s w)
  | .wrappingShl s w => opInts (bitShift true true s w)
  | .wrappingShr s w => opInts (bitShift false true s w)
  | .wrapping o s w => opInts fun a b => .ok (wrap s w (raw o a b))
  | .saturating o s w => opInts fun a b => .ok (clamp s w (raw o a b))
  | .neg s w => opInt fun a => fit s w (-a)
  | .cast s w => opInt (fit s w)
  | .rel o => opInts fun a b => .ok (.bool (rel o a b))
  | .range inc => opInts fun a b => rangeSet a b inc
  | .len => opList fun xs => .ok (.int (Int.ofNat xs.length))
  | .isEmpty => opList fun xs => .ok (.bool xs.isEmpty)
  | .toSet => opList fun xs => .ok (.list (toSet xs))
  | .union => opLists fun xs ys => .ok (.list (toSet (xs ++ ys)))
  | .inter => opLists fun xs ys => .ok (.list (xs.filter (mem · ys)))
  | .diff => opLists fun xs ys => .ok (.list (xs.filter fun x => !mem x ys))
  | .mem => opTwo fun
    | x, .list xs => .ok (.bool (mem x xs))
    | _, _ => bad "operand shape"
  | .subset => opLists fun xs ys => .ok (.bool (xs.all (mem · ys)))
  | .flatten => opList opFlatten
  | .subsets => opList opSubsets
  | .min => opList fun xs => orFault xs.head?
  | .max => opList fun xs => orFault xs.getLast?
  | .sum => opList total
  | .closure => opList closureOf
  | .reachable => opLists opReach
  | .toMap => opList opToMap
  | .get => opListWith fun m k => orFault (find k m)
  | .put => opPut
  | .keys => opList fun m => .ok (.list (keysOf m))
  | .hasKey => opListWith fun m k => .ok (.bool (find k m).isSome)
  | .remove => opListWith fun m k => .ok (.list (without m k))
  | .maps => opLists opMaps
  | .at => opListWith opAt
  | .setAt => opSetAt
  | .push => opListWith fun xs x => .ok (.list (xs ++ [x]))
  | .head => opList fun xs => orFault xs.head?
  | .tail => opList opTail
  | .slice => opSlice
  | .concat => opLists fun xs ys => .ok (.list (xs ++ ys))
  | .textOfChars => opList fun xs => .ok (.con 0 xs)
  | .textChars => fun
    | [.con 0 xs] => .ok (.list xs)
    | _ => bad "operand shape"
  | .proj i => opProj i
  | .floatArith _ => fun _ => bad "float operator"
  | .ratNew => opInts ratMk
  | .ratOf => opInt fun a => .ok (ratValue a 1)
  | .ratArith o => opRats (ratArith o)
  | .ratRel o => opRats fun a b c d => .ok (.bool (rel o (a * d) (c * b)))
  | .ratFloor => opRat fun a b => .ok (.int (a / b))
  | .ratCeil => opRat fun a b => .ok (.int (-(-a / b)))
  | .float w o => floatOp w o

/-! ## Patterns -/

/-- Match a constructor's arguments in order. -/
def fields (f : Pat → V → List V → Option (List V)) :
    List Pat → List V → List V → Option (List V)
  | [], [], env => some env
  | p :: ps, v :: vs, env => match f p v env with
    | some env => fields f ps vs env
    | none => none
  | _, _, _ => none

/-- The locals a match binds are pushed in the order the pattern names them. -/
def matches_ : Nat → Pat → V → List V → Option (List V)
  | 0, _, _, _ => none
  | n + 1, p, v, env => match p with
    | .wild => some env
    | .bind => some (v :: env)
    | .lit w => if w.same v then some env else none
    | .con i ps => match v with
      | .con j vs => if Nat.beq i j then fields (matches_ n) ps vs env else none
      | _ => none
    | .or ps => ps.findSome? fun p => matches_ n p v env

/-- More than any pattern that the reader takes (`depth`). A deeper one would match nothing here. -/
def patDepth : Nat := 12032

/-! ## Stored and ranged values -/

/-- `f` on every element, stopping at the first that does not hold. -/
def allOk {α} (f : α → Res Bool) : List α → Res Bool
  | [] => .ok true
  | x :: xs => match f x with
    | .ok true => allOk f xs
    | r => r

/-- A negative number where the type says `Nat` is a fault. -/
def natural (defs : Defs) : Nat → Ty → V → Res Bool
  | 0, _, _ => .gap .fuel
  | _ + 1, .nat, .int z => if isNeg z then .fault else .ok true
  | n + 1, .opt t, .con _ vs => allOk (natural defs n t) vs
  | n + 1, .res t e, .con i vs => allOk (natural defs n (if Nat.beq i 0 then t else e)) vs
  | n + 1, .tuple ts, .con _ vs => allOk (fun (t, v) => natural defs n t v) (ts.zip vs)
  | n + 1, .set t, .list vs | n + 1, .seq t, .list vs => allOk (natural defs n t) vs
  | n + 1, .map k v, .list ps => allOk (natural defs n (.tuple [k, v])) ps
  | _ + 1, _, _ => .ok true

/-- The engine's range check of a value against a declared type. It enters declarations,
containers, keys and payloads. A shape that does not fit is a gap. -/
def within (defs : Defs) : Nat → Ty → V → Res Bool
  | 0, _, _ => .gap .fuel
  | _ + 1, .never, _ => .ok true
  | _ + 1, .range a b, .int z => .ok (ile a z && ile z b)
  | n + 1, .data d, .con i vs => match (nth defs d).bind (nth · i) with
    | some ts => if Nat.beq ts.length vs.length then
        allOk (fun (t, v) => within defs n t v) (ts.zip vs) else bad "payload arity"
    | none => bad "constructor"
  | n + 1, .opt t, .con _ vs => allOk (within defs n t) vs
  | n + 1, .res t e, .con i vs => allOk (within defs n (if Nat.beq i 0 then t else e)) vs
  | n + 1, .tuple ts, .con _ vs => if Nat.beq ts.length vs.length then
      allOk (fun (t, v) => within defs n t v) (ts.zip vs) else bad "tuple arity"
  | n + 1, .set t, .list vs | n + 1, .seq t, .list vs => allOk (within defs n t) vs
  | n + 1, .map k v, .list ps => allOk (within defs n (.tuple [k, v])) ps
  | _ + 1, .bool, .bool _ | _ + 1, .int, .int _ | _ + 1, .nat, .int _ => .ok true
  | _ + 1, .bits _ _, .int _ | _ + 1, .rat, .con _ _ => .ok true
  | _ + 1, .char, .int _ | _ + 1, .float _, .int _ => .ok true
  | _ + 1, .text, .con tag _ => if Nat.beq tag 0 then .ok true else bad "value shape"
  | _ + 1, _, _ => bad "value shape"

def typeDepth : Nat := 12032

/-! ## Evaluation -/

/-- Candidate states of an action, in order with duplicates, and whether any enabled branch
faulted. A gap anywhere makes the whole run a gap. -/
inductive Run where
  | gap (g : Gap)
  | done (states : List V) (fault : Bool)

def Run.join : Run → Run → Run
  | .gap g, _ => .gap g
  | .done _ _, .gap g => .gap g
  | .done a f, .done b f' => .done (a ++ b) (f || f')

def runs {α} (f : α → Run) : List α → Run
  | [] => .done [] false
  | x :: xs => (f x).join (runs f xs)

/-- A large choice need not put one pending join per candidate on the stack.
Keep the right association so the first gap wins and states stay in order. -/
private def runsTR {α} (f : α → Run) (xs : List α) : Run :=
  xs.foldr (fun x tail => (f x).join tail) (.done [] false)

@[csimp] private theorem runs_eq_runsTR : @runs = @runsTR := by
  funext α f xs
  unfold runsTR
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [runs, List.foldr_cons, ih]

/-- Continue with a value. A fault in a guard or binding is a fault of its branch. -/
def Run.after {α} (r : Res α) (k : α → Run) : Run :=
  match r with
  | .ok v => k v
  | .fault => .done [] true
  | .gap g => .gap g

def evals (f : Core → Res V) : List Core → Res (List V)
  | [] => .ok []
  | e :: es => match f e with
    | .ok v => match evals f es with
      | .ok vs => .ok (v :: vs)
      | .fault => .fault
      | .gap g => .gap g
    | .fault => .fault
    | .gap g => .gap g

def quant (all : Bool) (f : V → Res V) : List V → Res V
  | [] => .ok (.bool all)
  | v :: vs => match f v with
    | .ok (.bool b) => match all, b with
      | true, true | false, false => quant all f vs
      | _, _ => .ok (.bool b)
    | .ok _ => bad "quantifier body"
    | .fault => .fault
    | .gap g => .gap g

def first (f : V → Res V) : List V → Res V
  | [] => .fault
  | v :: vs => match f v with
    | .ok (.bool true) => .ok v
    | .ok (.bool false) => first f vs
    | .ok _ => bad "choose body"
    | .fault => .fault
    | .gap g => .gap g

def gather (f : V → Res V) : List V → Res (List V)
  | [] => .ok []
  | v :: vs => match f v with
    | .ok (.list xs) => match gather f vs with
      | .ok ys => .ok (xs ++ ys)
      | .fault => .fault
      | .gap g => .gap g
    | .ok _ => bad "collected value"
    | .fault => .fault
    | .gap g => .gap g

/-- Compiled comprehensions keep the output so far in reverse order. Stop at the
first fault or gap, just as the recursive evaluator does. -/
private def gatherTR (f : V → Res V) (vs : List V) : Res (List V) :=
  go vs []
where
  go : List V → List V → Res (List V)
    | [], acc => .ok acc.reverse
    | v :: rest, acc => match f v with
      | .ok (.list xs) => go rest (xs.reverseAux acc)
      | .ok _ => bad "collected value"
      | .fault => .fault
      | .gap g => .gap g

private theorem gatherTR_go (f : V → Res V) (vs acc : List V) :
    gatherTR.go f vs acc = (gather f vs).bind (fun ys => .ok (acc.reverse ++ ys)) := by
  induction vs generalizing acc with
  | nil => simp [gatherTR.go, gather, Res.bind]
  | cons v vs ih =>
    rw [gatherTR.go, gather]
    cases f v with
    | ok x =>
      cases x with
      | list xs =>
        simp only [ih]
        cases gather f vs <;> simp [Res.bind]
      | _ => rfl
    | _ => rfl

@[csimp] private theorem gather_eq_gatherTR : gather = gatherTR := by
  funext f vs
  unfold gatherTR
  rw [gatherTR_go]
  cases gather f vs <;> rfl

/-- The first arm whose pattern matches and whose guard holds. -/
def select {β} (ev : List V → Core → Res V) (v : V) (env : List V) :
    List (Pat × Option Core × β) → Res (Option (List V × β))
  | [] => .ok none
  | (p, g, b) :: rest => match matches_ patDepth p v env with
    | none => select ev v env rest
    | some env' => match g with
      | none => .ok (some (env', b))
      | some c => match ev env' c with
        | .ok (.bool true) => .ok (some (env', b))
        | .ok (.bool false) => select ev v env rest
        | .ok _ => bad "guard"
        | .fault => .fault
        | .gap g => .gap g

/-- Arguments in order, so the last parameter is local 0. -/
def frame : List V → List V → List V
  | [], env => env
  | v :: vs, env => frame vs (v :: env)

def elements : Res V → Res (List V)
  | .ok (.list xs) => .ok xs
  | .ok _ => bad "domain"
  | .fault => .fault
  | .gap g => .gap g

/-- The evaluators for expressions and actions at one fuel. One recursion yields both, so the
kernel unfolds each fuel level once for a whole proof. -/
structure Interp where
  ev : List V → Core → Res V
  rn : List V → Act → Run

def onBool {α} (r : Res V) (yes no : Unit → α) (fault : α) (gap : Gap → α) : α :=
  match r with
  | .ok (.bool true) => yes ()
  | .ok (.bool false) => no ()
  | .ok _ => gap (.frame "condition")
  | .fault => fault
  | .gap g => gap g

abbrev Eval := List V → Core → Res V
abbrev Runner := List V → Act → Run

def evLocal (env : List V) (i : Nat) : Res V :=
  match nth env i with | some v => .ok v | none => bad "local"

def evCall (p : Prog) (ev : Eval) (env : List V) (f : Nat) (args : List Core) : Res V :=
  (evals (ev env) args).bind fun vs => match nth p.funcs f with
    | some b => ev (frame vs []) b
    | none => bad "function"

def evCollect (ev : Eval) (env : List V) (d b : Core) : Res V :=
  (elements (ev env d)).bind fun vs =>
    (gather (fun v => ev (v :: env) b) vs).bind fun xs => .ok (.list xs)

def evMatch (ev : Eval) (env : List V) (e : Core) (arms : List (Pat × Option Core × Core)) : Res V :=
  (ev env e).bind fun v => (select ev v env arms).bind fun
    | some (env', b) => ev env' b
    | none => bad "match"

def evStore (p : Prog) (ev : Eval) (env : List V) (t : Ty) (e : Core) : Res V :=
  (ev env e).bind fun v => (natural p.defs typeDepth t v).bind fun _ => .ok v

/-- An action is enabled if it has a successor. With a faulting branch this is a gap. -/
def evEnabled : Run → Res V
  | .done ws false => .ok (.bool !ws.isEmpty)
  | .done _ true => bad "enabled over a fault"
  | .gap g => .gap g

def evalStep (p : Prog) (I : Interp) (env : List V) : Core → Res V
  | .lit v => .ok v
  | .var i => evLocal env i
  | .op o args => (evals (I.ev env) args).bind (apply o)
  | .con i args => (evals (I.ev env) args).bind fun vs => .ok (.con i vs)
  | .list args => (evals (I.ev env) args).bind fun vs => .ok (.list vs)
  | .ite c t e => onBool (I.ev env c) (fun _ => I.ev env t) (fun _ => I.ev env e) .fault .gap
  | .let_ a b => (I.ev env a).bind fun v => I.ev (v :: env) b
  | .call f args => evCall p I.ev env f args
  | .all d b => (elements (I.ev env d)).bind (quant true fun v => I.ev (v :: env) b)
  | .exists_ d b => (elements (I.ev env d)).bind (quant false fun v => I.ev (v :: env) b)
  | .choose d b => (elements (I.ev env d)).bind (first fun v => I.ev (v :: env) b)
  | .collect d b => evCollect I.ev env d b
  | .match_ e arms => evMatch I.ev env e arms
  | .store t e => evStore p I.ev env t e
  | .enabled a => evEnabled (I.rn env a)
  | .unused => bad "unused function"

def rnCall (p : Prog) (I : Interp) (env : List V) (f : Nat) (args : List Core) : Run :=
  Run.after (evals (I.ev env) args) fun vs => match nth p.acts f with
    | some b => I.rn (frame vs []) b
    | none => .gap (.frame "action")

def rnBind (rn : Runner) (env : List V) (b : Act) : Run → Run
  | .gap g => .gap g
  | .done ws f => Run.join (.done [] f) (runs (fun w => rn (w :: env) b) ws)

def rnMatch (I : Interp) (env : List V) (part : Bool) (e : Core)
    (arms : List (Pat × Option Core × Act)) : Run :=
  Run.after (I.ev env e) fun v => Run.after (select I.ev v env arms) fun
    | some (env', b) => I.rn env' b
    | none => if part then .done [] false else .gap (.frame "match")

def runStep (p : Prog) (I : Interp) (env : List V) : Act → Run
  | .ret e => Run.after (I.ev env e) fun v => .done [v] false
  | .require c a => onBool (I.ev env c) (fun _ => I.rn env a) (fun _ => .done [] false)
      (.done [] true) .gap
  | .let_ e a => Run.after (I.ev env e) fun v => I.rn (v :: env) a
  | .ite c t e => onBool (I.ev env c) (fun _ => I.rn env t) (fun _ => I.rn env e) (.done [] true) .gap
  | .any d a => Run.after (elements (I.ev env d)) (runs fun v => I.rn (v :: env) a)
  | .arms as => runs (I.rn env) as
  | .call f args => rnCall p I env f args
  | .bind a b => rnBind I.rn env b (I.rn env a)
  | .match_ part e arms => rnMatch I env part e arms
  | .unused => .gap (.frame "unused action")

def interp (p : Prog) : Nat → Interp
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  | n + 1 => ⟨evalStep p (interp p n), runStep p (interp p n)⟩

/-- `interp` for compiled code, which would build every level of the fuel before the first step. -/
def interpLazy (p : Prog) : Nat → Interp
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  | n + 1 => ⟨fun env e => evalStep p (interpLazy p n) env e, fun env a => runStep p (interpLazy p n) env a⟩

@[csimp] theorem interp_lazy : @interp = @interpLazy := by
  funext p n
  induction n with
  | zero => rfl
  | succ n ih => rw [interp, interpLazy, ih]

def eval (p : Prog) (n : Nat) : List V → Core → Res V := (interp p n).ev
def run (p : Prog) (n : Nat) : List V → Act → Run := (interp p n).rn

/-- Fuel for one evaluation, `2 ^ 40`. It is there for the recursion to end, and it bounds no claim: the engine refuses a
recursion of more than 100,000 calls (`MAX_DEPTH` in `spock_engine/src/vm.rs`), and this leaves more than ten million steps
for each of them. The kernel unfolds a step only when it takes it. What it can do within a run's time and memory is far less. -/
def budget : Nat := 1099511627776

end F0.V11
