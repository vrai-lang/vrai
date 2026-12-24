import V11Value

/-!
# IEEE 754 binary16, binary32 and binary64, and OCP E4M3FN, on exact integers

A finite number of a width is a whole number of units, where a unit is the smallest subnormal:
`2^-24`, `2^-149` or `2^-1074`, and `2^-9` for `f8`. So a sum of finite numbers is a sum of integers, a product is a
product of integers over `2^unit`, and rounding is one division. No machine float is used.

A float is its bits, a `Nat`, beside its width. NaN has one representative per width. The meaning is
that of `spock_ir/src/float.rs`.

`f8` is E4M3FN of the OCP: a bias of 7, numbers up to ±448 and no infinity. Its highest exponent has
numbers too, and only the last significand there is NaN. What is too large, and an infinity of another
width, is that one NaN `0x7F`, whatever its sign.
-/

namespace F0.V11.Ieee

inductive Width where | f8 | f16 | f32 | f64
  deriving DecidableEq, Repr

namespace Width
/-- All bits, the stored bits of the significand, and the bits of the exponent. -/
def bits : Width → Nat | .f8 => 8 | .f16 => 16 | .f32 => 32 | .f64 => 64
def frac : Width → Nat | .f8 => 3 | .f16 => 10 | .f32 => 23 | .f64 => 52
def expo : Width → Nat | .f8 => 4 | .f16 => 5 | .f32 => 8 | .f64 => 11
/-- The smallest subnormal is `2^-unit`. -/
def unit : Width → Nat | .f8 => 9 | .f16 => 24 | .f32 => 149 | .f64 => 1074
/-- The largest exponent of a finite number, counted from that of the subnormals. -/
def top : Width → Nat | .f8 => 14 | w => 2 ^ w.expo - 3
def sign (w : Width) : Nat := 2 ^ (w.expo + w.frac)
def hasInf : Width → Bool | .f8 => false | .f16 | .f32 | .f64 => true
/-- The first magnitude that is no number: an infinity if there is one, and otherwise NaN. -/
def inf : Width → Nat | .f8 => 0x7F | w => (2 ^ w.expo - 1) * 2 ^ w.frac
def nan : Width → Nat | .f8 => 0x7F | w => w.inf + 2 ^ (w.frac - 1)
end Width

/-- What bits say. `fin neg exp sig` is `± sig * 2^exp` units. -/
inductive Num where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (exp sig : Nat)
  deriving DecidableEq, Repr

def signed (w : Width) (neg : Bool) (m : Nat) : Nat := if neg then w.sign + m else m

/-- An infinity, or a number that is too large. Without infinities it is NaN and has no sign. -/
def Width.big (w : Width) (neg : Bool) : Nat := if w.hasInf then signed w neg w.inf else w.nan

/-- A biased exponent of 0 is a subnormal or a zero, and has the scale of exponent 1. -/
def finite (w : Width) (neg : Bool) (m : Nat) : Num :=
  match m / 2 ^ w.frac with
  | 0 => .fin neg 0 (m % 2 ^ w.frac)
  | e + 1 => .fin neg e (2 ^ w.frac + m % 2 ^ w.frac)

def magnitude (w : Width) (neg : Bool) (m : Nat) : Num :=
  if Nat.ble w.inf m then if w.hasInf && Nat.beq m w.inf then .inf neg else .nan else finite w neg m

def unpack (w : Width) (b : Nat) : Num :=
  if Nat.ble w.sign b then magnitude w true (b - w.sign) else magnitude w false b

def pack (w : Width) : Num → Nat
  | .nan => w.nan
  | .inf neg => w.big neg
  | .fin neg e s => signed w neg (e * 2 ^ w.frac + s)

/-! ## Rounding -/

/-- The nearest significand and its exponent for `num / den` units, a tie going to the even one, as
if no exponent were too large. The significand may be `2^(frac + 1)`, which `pack` carries. -/
def nearest (w : Width) (num den : Nat) : Nat × Nat :=
  let e := (num / den).log2 - w.frac
  let d := den * 2 ^ e
  let s := num / d
  let r := 2 * (num % d)
  (e, if Nat.ble r d && (!Nat.beq r d || Nat.beq (s % 2) 0) then s else s + 1)

/-- The bits of a magnitude, or what is too large. -/
def clip (w : Width) (neg : Bool) (m : Nat) : Nat := if Nat.blt m w.inf then signed w neg m else w.big neg

/-- `± num / den` units, rounded once. What is too large is an infinity, or the NaN of `f8`. What is
too small is a zero with the sign. -/
def round (w : Width) (neg : Bool) (num den : Nat) : Nat :=
  let (e, s) := nearest w num den
  clip w neg (e * 2 ^ w.frac + s)

/-! ## Arithmetic -/

/-- The units of a finite number. -/
def units (neg : Bool) (e s : Nat) : Int :=
  if neg then -(Int.ofNat (s * 2 ^ e)) else Int.ofNat (s * 2 ^ e)

/-- An exact zero is positive, except as the sum of two negative numbers. -/
def ofUnits (w : Width) (neg : Bool) (z : Int) : Nat :=
  match z with
  | .ofNat 0 => signed w neg 0
  | .ofNat (n + 1) => round w false (n + 1) 1
  | .negSucc n => round w true (n + 1) 1

def Num.neg : Num → Num
  | .nan => .nan
  | .inf n => .inf !n
  | .fin n e s => .fin (!n) e s

def Num.abs : Num → Num
  | .nan => .nan
  | .inf _ => .inf false
  | .fin _ e s => .fin false e s

def Num.add (w : Width) : Num → Num → Nat
  | .nan, _ | _, .nan => w.nan
  | .inf a, .inf b => if a == b then w.big a else w.nan
  | .inf a, .fin .. | .fin .., .inf a => w.big a
  | .fin a e s, .fin b f t => ofUnits w (a && b) (units a e s + units b f t)

def Num.mul (w : Width) : Num → Num → Nat
  | .nan, _ | _, .nan => w.nan
  | .inf a, .inf b => w.big (a != b)
  | .inf a, .fin b _ s | .fin b _ s, .inf a =>
    if Nat.beq s 0 then w.nan else w.big (a != b)
  | .fin a e s, .fin b f t => round w (a != b) (s * 2 ^ e * (t * 2 ^ f)) (2 ^ w.unit)

/-- `FloatVal::negate`: the sign of a NaN does not change. -/
def neg (w : Width) (a : Nat) : Nat := pack w (unpack w a).neg
def add (w : Width) (a b : Nat) : Nat := (unpack w a).add w (unpack w b)
def sub (w : Width) (a b : Nat) : Nat := (unpack w a).add w (unpack w b).neg
def mul (w : Width) (a b : Nat) : Nat := (unpack w a).mul w (unpack w b)
/-- `FloatVal::abs`: a NaN stays as it is. -/
def abs (w : Width) (a : Nat) : Nat := pack w (unpack w a).abs

/-- A quotient, rounded once. A number over zero is an infinity, and zero over zero is NaN. -/
def Num.div (w : Width) : Num → Num → Nat
  | .nan, _ | _, .nan | .inf _, .inf _ => w.nan
  | .inf a, .fin b _ _ => w.big (a != b)
  | .fin a _ _, .inf b => signed w (a != b) 0
  | .fin a e s, .fin b f t =>
    if Nat.beq t 0 then if Nat.beq s 0 then w.nan else w.big (a != b)
    else round w (a != b) (s * 2 ^ e * 2 ^ w.unit) (t * 2 ^ f)

/-- What is left after a quotient cut toward zero. It is exact (`rem_exact`), and a zero has the
sign of the dividend. -/
def Num.rem (w : Width) : Num → Num → Nat
  | .nan, _ | _, .nan | .inf _, _ => w.nan
  | .fin a e s, .inf _ => pack w (.fin a e s)
  | .fin a e s, .fin b f t =>
    if Nat.beq t 0 then w.nan else ofUnits w a ((units a e s).tmod (units b f t))

/-- The largest number whose square is at most `n`, for `n < 4 ^ k`. -/
def root : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    let r := 2 * root k (n / 4)
    if Nat.ble ((r + 1) * (r + 1)) n then r + 1 else r

/-- `nearest` for the square root of `n`. The root is irrational or whole, so it is compared with
the midpoint `m / 2` of two significands by squares. -/
def nearestRoot (w : Width) (n : Nat) : Nat × Nat :=
  let e := n.log2 / 2 - w.frac
  let s := root (w.frac + 1) (n / 4 ^ e)
  let m := (2 * s + 1) * 2 ^ e
  (e, if Nat.ble (4 * n) (m * m) && (!Nat.beq (4 * n) (m * m) || Nat.beq (s % 2) 0) then s else s + 1)

/-- The root of `-0.0` is `-0.0`. Any other negative number has none. -/
def Num.sqrt (w : Width) : Num → Nat
  | .nan => w.nan
  | .inf n => if n then w.nan else w.big false
  | .fin n e s =>
    if Nat.beq s 0 then signed w n 0 else if n then w.nan else
      let (e, s) := nearestRoot w (s * 2 ^ e * 2 ^ w.unit)
      clip w false (e * 2 ^ w.frac + s)

/-! ## Whole numbers -/

/-- Where a number that is not whole goes. -/
inductive Toward where | down | up | even | zero
  deriving DecidableEq, Repr

/-- Does the magnitude `q + r / d` go to `q + 1`, and not to `q`? -/
def Toward.away (t : Toward) (neg : Bool) (q r d : Nat) : Bool :=
  match t with
  | .down => neg && !Nat.beq r 0
  | .up => !neg && !Nat.beq r 0
  | .even => Nat.blt d (2 * r) || Nat.beq (2 * r) d && Nat.beq (q % 2) 1
  | .zero => false

/-- The whole magnitude that `± x` units go to. -/
def Toward.whole (t : Toward) (w : Width) (neg : Bool) (x : Nat) : Nat :=
  if t.away neg (x / 2 ^ w.unit) (x % 2 ^ w.unit) (2 ^ w.unit) then x / 2 ^ w.unit + 1 else x / 2 ^ w.unit

/-- Every width holds the result (`integral_exact`). A zero keeps the sign of its argument. -/
def Num.integral (w : Width) (t : Toward) : Num → Nat
  | .fin n e s => round w n (t.whole w n (s * 2 ^ e) * 2 ^ w.unit) 1
  | x => pack w x

/-- A whole number, rounded once. -/
def whole (w : Width) (z : Int) : Nat := ofUnits w false (z * Int.ofNat (2 ^ w.unit))

/-- Why there is no `Int`. -/
inductive Fault where | notFinite | range
  deriving DecidableEq, Repr

/-- The part before the point, if it is from `-2^63` up to and not `2^63`. -/
def Num.toInt (w : Width) : Num → Except Fault Int
  | .fin n e s =>
    let q := s * 2 ^ e / 2 ^ w.unit
    if n then if Nat.ble q (2 ^ 63) then .ok (-Int.ofNat q) else .error .range
    else if Nat.blt q (2 ^ 63) then .ok (Int.ofNat q) else .error .range
  | _ => .error .notFinite

def floor (w : Width) (a : Nat) : Nat := (unpack w a).integral w .down
def ceil (w : Width) (a : Nat) : Nat := (unpack w a).integral w .up
/-- `round_ties_even`. The name `round` is that of the rounding to a width. -/
def roundEven (w : Width) (a : Nat) : Nat := (unpack w a).integral w .even
def trunc (w : Width) (a : Nat) : Nat := (unpack w a).integral w .zero
def toInt (w : Width) (a : Nat) : Except Fault Int := (unpack w a).toInt w

/-! ## Comparison and classification -/

/-- `none` is unordered. The two zeros are equal. -/
def Num.cmp : Num → Num → Option Ordering
  | .nan, _ | _, .nan => none
  | .inf a, .inf b => some (bcmp b a)
  | .inf a, .fin .. => some (if a then .lt else .gt)
  | .fin .., .inf b => some (if b then .gt else .lt)
  | .fin a e s, .fin b f t => some (icmp (units a e s) (units b f t))

def cmp (w : Width) (a b : Nat) : Option Ordering := (unpack w a).cmp (unpack w b)

def eq (w : Width) (a b : Nat) : Bool := match cmp w a b with | some .eq => true | _ => false
def ne (w : Width) (a b : Nat) : Bool := !eq w a b
def lt (w : Width) (a b : Nat) : Bool := match cmp w a b with | some .lt => true | _ => false
def le (w : Width) (a b : Nat) : Bool :=
  match cmp w a b with | some .lt | some .eq => true | _ => false
def gt (w : Width) (a b : Nat) : Bool := match cmp w a b with | some .gt => true | _ => false
def ge (w : Width) (a b : Nat) : Bool :=
  match cmp w a b with | some .gt | some .eq => true | _ => false

def isNaN (w : Width) (a : Nat) : Bool := match unpack w a with | .nan => true | _ => false
def isInf (w : Width) (a : Nat) : Bool := match unpack w a with | .inf _ => true | _ => false
def isFinite (w : Width) (a : Nat) : Bool := match unpack w a with | .fin .. => true | _ => false
def isZero (w : Width) (a : Nat) : Bool :=
  match unpack w a with | .fin _ _ s => Nat.beq s 0 | _ => false

/-! ## Bits -/

/-- `FloatVal::from_bits`: raw bits of the width, with every NaN replaced by the canonical one. -/
def ofBits (w : Width) (raw : Nat) : Nat := pack w (unpack w (raw % 2 ^ w.bits))

/-- Bits that some float has. -/
def canonical (w : Width) (b : Nat) : Bool :=
  Nat.blt b (2 ^ w.bits) && (!isNaN w b || Nat.beq b w.nan)

/-- One rounding into another width. `Cast` in Rust, which goes through `f64`. -/
def convert (v w : Width) (a : Nat) : Nat :=
  match unpack v a with
  | .nan => w.nan
  | .inf n => w.big n
  | .fin n e s => round w n (s * 2 ^ e * 2 ^ w.unit) (2 ^ v.unit)

/-- A width in which Rust does not calculate itself. It goes through `f64`, and rounds again. -/
def Width.small : Width → Bool | .f8 | .f16 => true | .f32 | .f64 => false

def through (w : Width) (f : Width → Num → Num → Nat) (a b : Nat) : Nat :=
  if w.small then convert .f64 w (f .f64 (unpack .f64 (convert w .f64 a)) (unpack .f64 (convert w .f64 b)))
  else f w (unpack w a) (unpack w b)

def div (w : Width) (a b : Nat) : Nat := through w Num.div a b
def rem (w : Width) (a b : Nat) : Nat := through w Num.rem a b
def sqrt (w : Width) (a : Nat) : Nat := through w (fun v x _ => x.sqrt v) a a

/-- `FloatVal::from_i64`. Only `f32` and `f64` are reached in one rounding. -/
def fromInt (w : Width) (z : Int) : Nat := if w.small then convert .f64 w (whole .f64 z) else whole w z

/-- `Cast`, which leaves a float of the same width alone. -/
def cast (v w : Width) (a : Nat) : Nat := if v = w then a else convert v w a

/-- The other one if one is NaN. `-0.0` is below `+0.0`. -/
def minNum (w : Width) (a b : Nat) : Nat :=
  if isNaN w a then b else if isNaN w b then a
  else if lt w a b || eq w a b && Nat.ble w.sign a then a else b
def maxNum (w : Width) (a b : Nat) : Nat :=
  if isNaN w a then b else if isNaN w b then a
  else if gt w a b || eq w a b && !Nat.ble w.sign a then a else b

/-! ## The operations by the names of `FloatOp`, with their types -/

/-- Every operation of `spock_ir::float::FloatOp`. Each is one of a width: that of its operands, or
in `fromBits`, `fromInt` and the three constants that of its result. -/
inductive Op where
  | add | sub | mul | div | rem | neg | abs | min | max | floor | ceil | round | trunc | sqrt
  | eq | ne | lt | le | gt | ge | totalEq | isNaN | isInfinite | isFinite
  | toBits | fromBits | cast (to : Width) | fromInt | toInt | nan | inf | negInf
  deriving DecidableEq, Repr

inductive Kind where
  | float (w : Width)
  /-- An unsigned bit vector of `n` bits. -/
  | bits (n : Nat)
  /-- `Int`, of 64 bits. -/
  | int
  | bool
  deriving DecidableEq, Repr

inductive Val where
  | float (w : Width) (b : Nat)
  | bits (n b : Nat)
  | int (z : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

def Val.kind : Val → Kind
  | .float w _ => .float w
  | .bits n _ => .bits n
  | .int _ => .int
  | .bool _ => .bool

/-- Is there such a value of its kind? -/
def Val.ok : Val → Bool
  | .float w b => canonical w b
  | .bits n b => Nat.blt b (2 ^ n)
  | .int (.ofNat n) => Nat.blt n (2 ^ 63)
  | .int (.negSucc n) => Nat.blt n (2 ^ 63)
  | .bool _ => true

def Op.takes (w : Width) : Op → List Kind
  | .add | .sub | .mul | .div | .rem | .min | .max
  | .eq | .ne | .lt | .le | .gt | .ge | .totalEq => [.float w, .float w]
  | .neg | .abs | .floor | .ceil | .round | .trunc | .sqrt
  | .isNaN | .isInfinite | .isFinite | .toBits | .cast _ | .toInt => [.float w]
  | .fromBits => [.bits w.bits]
  | .fromInt => [.int]
  | .nan | .inf | .negInf => []

def Op.gives (w : Width) : Op → Kind
  | .eq | .ne | .lt | .le | .gt | .ge | .totalEq | .isNaN | .isInfinite | .isFinite => .bool
  | .toBits => .bits w.bits
  | .cast v => .float v
  | .toInt => .int
  | _ => .float w

inductive Out where
  | val (v : Val)
  /-- An error of the engine. Only `toInt` has one. -/
  | fault (f : Fault)
  /-- No rule. Never a fault and never a verdict. -/
  | gap (o : Op)
  deriving DecidableEq, Repr

/-- The rule of each operation, for arguments that `eval` has checked. -/
def apply (w : Width) (o : Op) (as : List Val) : Out :=
  let float b := Out.val (.float w b)
  let bool b := Out.val (.bool b)
  match o, as with
  | .add, [.float _ a, .float _ b] => float (add w a b)
  | .sub, [.float _ a, .float _ b] => float (sub w a b)
  | .mul, [.float _ a, .float _ b] => float (mul w a b)
  | .div, [.float _ a, .float _ b] => float (div w a b)
  | .rem, [.float _ a, .float _ b] => float (rem w a b)
  | .min, [.float _ a, .float _ b] => float (minNum w a b)
  | .max, [.float _ a, .float _ b] => float (maxNum w a b)
  | .neg, [.float _ a] => float (neg w a)
  | .abs, [.float _ a] => float (abs w a)
  | .floor, [.float _ a] => float (floor w a)
  | .ceil, [.float _ a] => float (ceil w a)
  | .round, [.float _ a] => float (roundEven w a)
  | .trunc, [.float _ a] => float (trunc w a)
  | .sqrt, [.float _ a] => float (sqrt w a)
  | .eq, [.float _ a, .float _ b] => bool (eq w a b)
  | .ne, [.float _ a, .float _ b] => bool (ne w a b)
  | .lt, [.float _ a, .float _ b] => bool (lt w a b)
  | .le, [.float _ a, .float _ b] => bool (le w a b)
  | .gt, [.float _ a, .float _ b] => bool (gt w a b)
  | .ge, [.float _ a, .float _ b] => bool (ge w a b)
  | .totalEq, [.float _ a, .float _ b] => bool (Nat.beq a b)
  | .isNaN, [.float _ a] => bool (isNaN w a)
  | .isInfinite, [.float _ a] => bool (isInf w a)
  | .isFinite, [.float _ a] => bool (isFinite w a)
  | .toBits, [.float _ a] => .val (.bits w.bits a)
  | .fromBits, [.bits _ a] => float (ofBits w a)
  | .cast v, [.float _ a] => .val (.float v (cast w v a))
  | .fromInt, [.int z] => float (fromInt w z)
  | .toInt, [.float _ a] => match toInt w a with | .ok z => .val (.int z) | .error f => .fault f
  | .nan, [] => float w.nan
  | .inf, [] => float (w.big false)
  | .negInf, [] => float (w.big true)
  | o, _ => .gap o

/-- An operation of `w` on arguments. A wrong number of them, one of another kind and one that is no
value of its kind are gaps, and nothing else is (`eval_gap`). -/
def eval (w : Width) (o : Op) (as : List Val) : Out :=
  if as.map Val.kind = o.takes w ∧ as.all Val.ok = true then apply w o as else .gap o

end F0.V11.Ieee
