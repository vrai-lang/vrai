# Floats: the interface of 13F and 15F

IEEE 754 binary16, binary32 and binary64, and OCP `f8` (E4M3FN), on exact integers. This lane adds
files and changes none. No claim of v1.1 uses it yet: `V11Core.exact` still holds only whole numbers up to 2^24, and `fp_drift_vs_rational` is still
refused. 13C connects it after an independent review.

| File | What it is |
| --- | --- |
| `V11Float.lean` | Bits, rounding, operations, comparison, classification. Becomes part of the meaning of a claim. |
| `V11FloatLiteral.lean` | Decimal literals. Becomes part of the meaning of a claim. |
| `V11FloatCodec.lean` | Floats as `V`, the total order, and the wire `(width, bits)`. |
| `V11FloatRound.lean`, `V11FloatWider.lean` | The proofs about rounding, wider widths and whole numbers. |
| `V11FloatOps.lean` | The proofs about `div`, `rem`, `sqrt`, whole numbers, conversions, `min`/`max` and the typed `eval`. |
| `V11FloatOrder.lean` | Rust's `total_cmp` word for word, and the proof that `V.cmp` on keys is it, at any depth. |
| `V11FloatVectors.lean`, `V11FloatOpVectors.lean` | Tables and the example's runs, evaluated by the kernel. |
| `V11FloatOcp.lean` | What is particular to `f8`: its 256 encodings, its overflow, and its tables. |
| `V11FloatWire.lean` | Reads the wire from JSON. For untrusted tools. No proof may import it. |

```
cd controls/float
just build BUILD LEAN
just controls BUILD OUT LEAN
just parity BUILD OUT LEAN
just pins BASE
```

## Representation

```lean
namespace F0.V11.Ieee
inductive Width | f8 | f16 | f32 | f64
inductive Num | nan | inf (neg : Bool) | fin (neg : Bool) (exp sig : Nat)
def unpack (w : Width) (b : Nat) : Num
def pack   (w : Width) : Num → Nat
def canonical (w : Width) (b : Nat) : Bool       -- fits the width, and a NaN is the canonical one
```

A float is its bits, a `Nat`. A finite number is `± sig * 2^exp` units, a unit being the smallest subnormal
(`2^-9`, `2^-24`, `2^-149`, `2^-1074`), so exponents are never negative and a sum is exact on integers. `unpack_pack` and
`pack_unpack` say that canonical bits and valid numbers are the same thing. The canonical NaNs are `0x7F`,
`0x7E00`, `0x7FC00000` and `0x7FF8000000000000`.

## Operations

```lean
def round (w) (neg : Bool) (num den : Nat) : Nat  -- ± num/den units, rounded once
def add sub mul (w) (a b : Nat) : Nat
def neg (w) (a : Nat) : Nat
def eq ne lt le gt ge (w) (a b : Nat) : Bool
def isNaN isInf isFinite isZero (w) (a : Nat) : Bool
def div rem minNum maxNum (w) (a b : Nat) : Nat
def sqrt abs floor ceil roundEven trunc (w) (a : Nat) : Nat
def toInt (w) (a : Nat) : Except Fault Int        -- notFinite, or range outside [-2^63, 2^63)
def fromInt (w) (z : Int) : Nat
def cast (v w) (a : Nat) : Nat                    -- the same bits if v = w
def ofBits (w) (raw : Nat) : Nat                  -- FloatVal::from_bits
def convert (v w) (a : Nat) : Nat                 -- one rounding into another width

inductive Kind | float (w : Width) | bits (n : Nat) | int | bool
inductive Val  | float (w : Width) (b : Nat) | bits (n b : Nat) | int (z : Int) | bool (b : Bool)
inductive Out  | val (v : Val) | fault (f : Fault) | gap (o : Op)
def Op.takes (w) : Op → List Kind                 -- the kinds of the arguments, and so the arity
def Op.gives (w) : Op → Kind
def eval (w) (o : Op) (as : List Val) : Out       -- by the names of FloatOp
```

| Theorem | What it says |
| --- | --- |
| `nearest_spec` | Nothing with a significand of the width is nearer than the result, and on a tie the result is even. |
| `over_iff`, `round_over`, `round_fits` | A result is too large exactly if, rounded, it reaches `Width.limit`, `2^(top+1)` significands or 480 for `f8`. Then it is `w.big`, an infinity or the NaN of `f8`. Otherwise it has the nearest value. |
| `round_exact` | What a width holds exactly is not changed. |
| `add_canonical` and so on | Every result is canonical. |
| `cmp_none`, `unordered` | With a NaN, `!=` is true and every other comparison is false. |
| `viaF64_add`, `viaF64_sub`, `viaF64_mul` | Rust's `f8` and `f16`, which calculate in `f64` and round back, give the same bits. |
| `viaF64_cmp` | Comparing in `f64`, as Rust does, is comparing. For `f8`, `f16` and `f32`. |
| `whole_add`, `whole_sub`, `whole_cmp`, `whole_literal` | On the whole numbers that `V11Core.exact` allows, nothing changes. |

| `eval_typed`, `eval_gap` | Arguments that `Op.takes` asks for give a value of the kind `Op.gives`, or a fault of `toInt`. Any others are a `.gap`. |
| `nearestRoot_spec`, `sqrt_fits` | No number of the width is nearer to the root, compared by squares. A root never overflows. |
| `rem_exact`, `rem_direct` | The remainder is exact, with the sign of the dividend also if it is zero. Through `f64` it is the same. |
| `whole_spec`, `integral_exact` | `floor`, `ceil`, `round` (ties to even) and `trunc` give that whole number exactly, and keep the sign of a zero. |
| `toInt_iff`, `toInt_range` | `toInt` is the truncated value exactly if that is an `i64`. |
| `viaF64_cast` | A cast through `f64`, as in Rust, is the cast. |
| `minNum_nan`, `minNum_key` | `min` and `max` ignore one NaN, and otherwise choose by the key, so `-0.0 < +0.0`. |

**What changed since 13F.** `eval` takes `List Val` and not `List Nat`. `Out.float` and `Out.bool` are `Out.val` of a
`Val`. `Op.cast` has its target. The functions on bits are as they were.

**`f8` and `f16` go through `f64`.** Their `div`, `rem`, `sqrt` and `fromInt` round to `f64` and then again, as
`spock_ir/src/float.rs` does (`through`, `Width.small`). `f32` and `f64` round once. That the two roundings of a
quotient, a root or an integer are one is **not** proved, and nothing here needs it. For `rem` it is (`rem_direct`).

The `viaF64` theorems are about `convert` and the operations of this file. That Rust computes those is observed by
`just parity`, not proved. An exact zero is `+0.0`, except as a sum of two negative zeros. `neg` keeps a NaN.

**Gaps.** Every operation of `FloatOp` has a rule. `.gap` is left for arguments of another kind, width or number.
`isZero` has no method in the language.

## OCP `f8`

`Width.f8` is E4M3FN: a bias of 7, both zeros, numbers up to ±448 (`0x7E`, `0xFE`), no infinity, and one canonical NaN
`0x7F`. `0xFF` is a NaN that `ofBits` makes `0x7F` and `decode` refuses.

- **Overflow is `0x7F` on both sides of zero, never `0xFF`** (`f8_overflow`), and so is an infinity of another width
  (`f8_infinity`) and `.inf` and `.negInf`. `f8_unsigned`: no canonical result is `0xFF`.
- 464 is the tie between 448 and a 480 that does not exist, and goes to 448, which is even. The next `f64` is NaN.
- The model has one rounding for all widths. `Width.inf` is the first magnitude that is no number, `Width.hasInf` says
  whether it is an infinity, and `w.big neg` is what a result that is too large becomes. Use `w.big`, not `w.inf`.
- `isInf` is false for every `f8`, so `x / 0.0` is NaN and `toInt` of it is `notFinite`.
- `f8` literals, keys, operations and the wire `[8,56]` came together. `V11Elab` has no type `f8` or `f16` yet. When it
  does, their names must not be added to `disordered`.

## Literals

`literal (want : Option Width) (raw : String) : Except LiteralError (Width × Nat)`. The text is what the lexer calls
a float, without a sign. A suffix decides the width, then the expected type, and otherwise it is `f64`. The caller
refuses a suffix that is not the expected type. `literal_exact`: the result is the exact decimal value, rounded once
at its own width. Exponents of any size are cheap. A literal has no sign: `-465.0f8` is `neg` of `0x7F`, which is `0x7F`.

Where a `Rational` is expected, keep `V11Elab.decimal`. There `0.1` is 1/10 and a suffix is an error, as in Rust.

## Values and order

`toV w b` is `V.int (key w b)`, and `ofV w` accepts exactly the values that `toV` gives (`ofV_toV`, `toV_ofV`).

- `toV_inj`: equal values are equal bits. So `-0.0` and `+0.0` are two states, and NaN is one.
- `key_lt`, `key_zeros`, `key_nan`: the key extends `<`, puts `-0.0` just before `+0.0` (`key_eq`), and NaN last. That is
  `totalOrder` on canonical bits, and by `toV_cmp` it is `V.cmp`. `key_order` shows that the bits as unsigned
  integers are in another order: never store them in `V.int`.
- `total_cmp`: `V.cmp (toV w a) (toV w b) = totalCmp w a b` for canonical bits. `totalCmp` is `f64::total_cmp` as
  Rust writes it, on the 64-bit word. `cmp_toV`, `allCmp_toV` and `same_toV` extend it to the values that hold floats
  (`E`, compared as in `spock_engine/src/order.rs`): tuples, structs, sequences, sets, maps and variants. Both
  `totalCmp` and `E.cmp` are transcriptions of Rust, which `just parity` observes on `f16` neighbours, pairs and `ordered.spock`.

### Lifting the refusal of sets and keys

`V11Elab` still refuses a float in a set element or a map key. This lane does not edit it. The proofs are ready, and
the integration is these two edits, once each value of type `.float w` is a `toV` key (step 1 below) **and not before**:

```diff
 def disordered (env : Env) : Nat → List String → TypeExpr → Bool
-    | .path ⟨[x], _⟩ ts => ["String", "f32", "f64"].contains x.text || ts.any (go seen) ||
+    | .path ⟨[x], _⟩ ts => x.text == "String" || ts.any (go seen) ||

 def ordered (env : Env) (t : Ty) : Bool :=
-    | .rat | .text | .float _ => true
+    | .rat | .text => true
```

- `Rational` and `String` stay refused: `V.cmp` still orders those in its own way.
- `v11/controls.py` has the case "floats are elements" (`self.heat in {3.0}`), which expects "unordered element". It
  has to become a claim that is read, with `{-0.0, 0.0}` as two elements and `choose` as in `ordered.spock`.
- Tried in a scratch copy of 15F: `V11Elab` and all that imports it (`V11System`, `V11Constrain`, `V11Cert`,
  `V11Audit` and the rest) compile with the two edits. The corpus and the controls of the front end were not run on it.
- Sets, `in` and map lookup compare with `V.cmp`, so NaN is one element and the zeros are two. `==` between
  floats stays `eq`.

## The wire

One float is `(width, bits)`, in JSON `[32,1065353217]`: two whole numbers, the bits unsigned and canonical, from
`FloatVal { ty, bits }` as `[ty.bits(), bits]`. 64 bits do not fit a JavaScript number, so no tool may pass it
through one.

```lean
structure Wire where width bits : Nat
inductive WireError | width | range | nan
def encode (w : Width) (b : Nat) : Wire
def decode (w : Width) (x : Wire) : Except WireError Nat      -- w is the declared type
def readFloat (w : Width) (j : Json) : Except String Nat       -- V11FloatWire, untrusted
```

- `decode_iff`: `decode w x = .ok b` exactly if `x = encode w b` and `b` is canonical. There is no repair.
- `decode_encode`: every canonical float comes back, `-0.0` included.
- `decode_inj`, `decode_width`: two wires are never one float, and no wire has two widths.
- Another width, too many bits, and a NaN with a sign or a payload are errors. So are the numbers and strings that
  `spock_report` writes for floats, which lose the width and, in Lean's `JsonNumber`, the sign of a zero.

## For 13C

1. In `V11Core`, a value of type `.float w` is one that `ofV` accepts. `.float` has no `f8` or `f16` in the type
   reader yet.
2. `==` and `!=` are `eq` and `ne` **only when the operands themselves are floats**. Inside a struct, tuple, sequence,
   `Option` or variant the engine compares bits: `(0.0, 1) != (-0.0, 1)` and `Some(nan) == Some(nan)`. `V.same` on
   `toV` does that. A literal pattern compares bits too, so `0.0` does not match `-0.0`. See `equality.spock`.
3. Unary minus is `neg`. `0 - x` is another function: it gives `+0.0` for `+0.0`.
4. Map each `.gap` of `eval` to a gap, never to a fault or a verdict. `.fault` is the engine's runtime error of
   `to_int`: `notFinite` is "cannot convert non-finite", and `range` is "does not fit in Int".
5. `V11Witness` reads a float with `readFloat` at its declared type. Replace the `.float _, .num` case and keep no
   fallback. Emit the wire on the trace and on the state set.
6. Add `V11FloatWire` to `V11Audit.searchModules`, and `V11Float`, `V11FloatLiteral` and `V11FloatCodec` to the file
   lists of P1, with whatever they import if the statement comes to rest on it.
7. Symbolic rules for floats stay refused. Nothing here is a rule about a range.
8. The exit on the example: `exact_rational_sum` safe, `f32_accumulation_drift` at step 10 (`0x3F800001`),
   `f16_overflow_nan` at step 12 (`0x7C00`). `drift_fails`, `rational_holds` and `gain_fails` hold for a transcription
   of the example in `V11FloatVectors`, not for its source. Source-bound claims are 13C's.

## Evidence

`just controls` audits every theorem (the three standard axioms, no search module, no machine float and no compiled
evaluation) and breaks the rules, the vectors and the codec one at a time. `just parity` builds `rust.rs` against
the crates of this tree and compares bits: all 65,536 `f16` patterns on one argument, every `f16` with eight others,
every tie from `f64` to `f16`, edges and seeded pairs of each width, literals halfway between floats, and texts that
are mostly no literals. Division and roots close to halfway, whole numbers and their ties, every length of `Int`,
and ties from `f64` to `f32` are groups of their own. For `f8` it is all 256 encodings and all 65,536 pairs with
every operation, every tie from each wider width with its neighbours on both sides of zero, and literals with a
sign. A sample, the faults of `toInt`, the order in `ordered.spock`, and the example itself, also run in
`spock_engine` on machine code and on the VM. It is observed evidence and never a verdict.
