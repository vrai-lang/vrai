import V11Value

/-!
# IEEE 754 binary16, binary32 and binary64 on exact integers

A finite number of a width is a whole number of units, where a unit is the smallest subnormal:
`2^-24`, `2^-149` or `2^-1074`. So a sum of finite numbers is a sum of integers, a product is a
product of integers over `2^unit`, and rounding is one division. No machine float is used.

A float is its bits, a `Nat`, beside its width. NaN has one representative per width. The meaning is
that of `spock_ir/src/float.rs`. OCP `f8` is another format and is not here.
-/

namespace F0.V11.Ieee

inductive Width where | f16 | f32 | f64
  deriving DecidableEq, Repr

namespace Width
/-- All bits, the stored bits of the significand, and the bits of the exponent. -/
def bits : Width → Nat | .f16 => 16 | .f32 => 32 | .f64 => 64
def frac : Width → Nat | .f16 => 10 | .f32 => 23 | .f64 => 52
def expo : Width → Nat | .f16 => 5 | .f32 => 8 | .f64 => 11
/-- The smallest subnormal is `2^-unit`. -/
def unit : Width → Nat | .f16 => 24 | .f32 => 149 | .f64 => 1074
/-- The largest exponent of a finite number, counted from that of the subnormals. -/
def top (w : Width) : Nat := 2 ^ w.expo - 3
def sign (w : Width) : Nat := 2 ^ (w.expo + w.frac)
def inf (w : Width) : Nat := (2 ^ w.expo - 1) * 2 ^ w.frac
def nan (w : Width) : Nat := w.inf + 2 ^ (w.frac - 1)
end Width

/-- What bits say. `fin neg exp sig` is `± sig * 2^exp` units. -/
inductive Num where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (exp sig : Nat)
  deriving DecidableEq, Repr

def signed (w : Width) (neg : Bool) (m : Nat) : Nat := if neg then w.sign + m else m

/-- A biased exponent of 0 is a subnormal or a zero, and has the scale of exponent 1. -/
def finite (w : Width) (neg : Bool) (m : Nat) : Num :=
  match m / 2 ^ w.frac with
  | 0 => .fin neg 0 (m % 2 ^ w.frac)
  | e + 1 => .fin neg e (2 ^ w.frac + m % 2 ^ w.frac)

def magnitude (w : Width) (neg : Bool) (m : Nat) : Num :=
  if Nat.ble w.inf m then if Nat.beq m w.inf then .inf neg else .nan else finite w neg m

def unpack (w : Width) (b : Nat) : Num :=
  if Nat.ble w.sign b then magnitude w true (b - w.sign) else magnitude w false b

def pack (w : Width) : Num → Nat
  | .nan => w.nan
  | .inf neg => signed w neg w.inf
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

/-- `± num / den` units, rounded once. What is too large is infinite, what is too small a zero, and
both keep the sign. -/
def round (w : Width) (neg : Bool) (num den : Nat) : Nat :=
  let (e, s) := nearest w num den
  signed w neg (Nat.min (e * 2 ^ w.frac + s) w.inf)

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

def Num.add (w : Width) : Num → Num → Nat
  | .nan, _ | _, .nan => w.nan
  | .inf a, .inf b => if a == b then signed w a w.inf else w.nan
  | .inf a, .fin .. | .fin .., .inf a => signed w a w.inf
  | .fin a e s, .fin b f t => ofUnits w (a && b) (units a e s + units b f t)

def Num.mul (w : Width) : Num → Num → Nat
  | .nan, _ | _, .nan => w.nan
  | .inf a, .inf b => signed w (a != b) w.inf
  | .inf a, .fin b _ s | .fin b _ s, .inf a =>
    if Nat.beq s 0 then w.nan else signed w (a != b) w.inf
  | .fin a e s, .fin b f t => round w (a != b) (s * 2 ^ e * (t * 2 ^ f)) (2 ^ w.unit)

/-- `FloatVal::negate`: the sign of a NaN does not change. -/
def neg (w : Width) (a : Nat) : Nat := pack w (unpack w a).neg
def add (w : Width) (a b : Nat) : Nat := (unpack w a).add w (unpack w b)
def sub (w : Width) (a b : Nat) : Nat := (unpack w a).add w (unpack w b).neg
def mul (w : Width) (a b : Nat) : Nat := (unpack w a).mul w (unpack w b)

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
  | .inf n => signed w n w.inf
  | .fin n e s => round w n (s * 2 ^ e * 2 ^ w.unit) (2 ^ v.unit)

/-! ## The operations with a meaning, by the names of `FloatOp` -/

/-- Every operation of `spock_ir::float::FloatOp`. -/
inductive Op where
  | add | sub | mul | div | rem | neg | abs | min | max | floor | ceil | round | trunc | sqrt
  | eq | ne | lt | le | gt | ge | totalEq | isNaN | isInfinite | isFinite
  | toBits | fromBits | cast | fromInt | toInt | nan | inf | negInf
  deriving DecidableEq, Repr

inductive Out where
  | float (b : Nat)
  | bool (b : Bool)
  /-- No rule. Never a fault and never a verdict. -/
  | gap (o : Op)
  deriving DecidableEq, Repr

/-- Arguments of the width `w`. An operation or an arity without a rule is a gap. -/
def eval (w : Width) : Op → List Nat → Out
  | .add, [a, b] => .float (add w a b)
  | .sub, [a, b] => .float (sub w a b)
  | .mul, [a, b] => .float (mul w a b)
  | .neg, [a] => .float (neg w a)
  | .eq, [a, b] => .bool (eq w a b)
  | .ne, [a, b] => .bool (ne w a b)
  | .lt, [a, b] => .bool (lt w a b)
  | .le, [a, b] => .bool (le w a b)
  | .gt, [a, b] => .bool (gt w a b)
  | .ge, [a, b] => .bool (ge w a b)
  | .isNaN, [a] => .bool (isNaN w a)
  | .isInfinite, [a] => .bool (isInf w a)
  | .isFinite, [a] => .bool (isFinite w a)
  | .nan, [] => .float w.nan
  | .inf, [] => .float w.inf
  | .negInf, [] => .float (signed w true w.inf)
  | o, _ => .gap o

end F0.V11.Ieee
