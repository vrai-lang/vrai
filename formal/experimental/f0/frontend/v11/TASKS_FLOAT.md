# Floats: the interface of 13F

IEEE 754 binary16, binary32 and binary64 on exact integers. This is the report of the lane, which added files and
changed none. 13C has since connected it to `V11Core`, `V11Elab` and the CLI:
[TASKS_W13C.md](../cli/TASKS_W13C.md). What follows about the rest of v1.1 is from before that.

| File | What it is |
| --- | --- |
| `V11Float.lean` | Bits, rounding, operations, comparison, classification. Becomes part of the meaning of a claim. |
| `V11FloatLiteral.lean` | Decimal literals. Becomes part of the meaning of a claim. |
| `V11FloatCodec.lean` | Floats as `V`, the total order, and the wire `(width, bits)`. |
| `V11FloatRound.lean`, `V11FloatWider.lean` | The proofs about rounding, wider widths and whole numbers. |
| `V11FloatVectors.lean` | Tables and the example's runs, evaluated by the kernel. |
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
inductive Width | f16 | f32 | f64
inductive Num | nan | inf (neg : Bool) | fin (neg : Bool) (exp sig : Nat)
def unpack (w : Width) (b : Nat) : Num
def pack   (w : Width) : Num → Nat
def canonical (w : Width) (b : Nat) : Bool       -- fits the width, and a NaN is the canonical one
```

A float is its bits, a `Nat`. A finite number is `± sig * 2^exp` units, a unit being the smallest subnormal
(`2^-24`, `2^-149`, `2^-1074`), so exponents are never negative and a sum is exact on integers. `unpack_pack` and
`pack_unpack` say that canonical bits and valid numbers are the same thing. The canonical NaNs are `0x7E00`,
`0x7FC00000` and `0x7FF8000000000000`.

## Operations

```lean
def round (w) (neg : Bool) (num den : Nat) : Nat  -- ± num/den units, rounded once
def add sub mul (w) (a b : Nat) : Nat
def neg (w) (a : Nat) : Nat
def eq ne lt le gt ge (w) (a b : Nat) : Bool
def isNaN isInf isFinite isZero (w) (a : Nat) : Bool
def ofBits (w) (raw : Nat) : Nat                  -- FloatVal::from_bits
def convert (v w) (a : Nat) : Nat                 -- one rounding into another width
def eval (w) : Op → List Nat → Out                -- by the names of FloatOp, and otherwise .gap
```

| Theorem | What it says |
| --- | --- |
| `nearest_spec` | Nothing with a significand of the width is nearer than the result, and on a tie the result is even. |
| `over_iff`, `round_over`, `round_fits` | A result is infinite exactly if it needs a larger exponent than the width has. Otherwise it has the nearest value. |
| `round_exact` | What a width holds exactly is not changed. |
| `add_canonical` and so on | Every result is canonical. |
| `cmp_none`, `unordered` | With a NaN, `!=` is true and every other comparison is false. |
| `viaF64_add`, `viaF64_sub`, `viaF64_mul` | Rust's `f16`, which calculates in `f64` and rounds back, gives the same bits. |
| `viaF64_cmp` | Comparing in `f64`, as Rust does, is comparing. For `f16` and `f32`. |
| `whole_add`, `whole_sub`, `whole_cmp`, `whole_literal` | On the whole numbers that `V11Core.exact` allows, nothing changes. |

The `viaF64` theorems are about `convert` and the operations of this file. That Rust computes those is observed by
`just parity`, not proved. An exact zero is `+0.0`, except as a sum of two negative zeros. `neg` keeps a NaN.

**Gaps.** `div`, `rem`, `abs`, `min`, `max`, `floor`, `ceil`, `round`, `trunc`, `sqrt`, `totalEq`, `toBits`, `fromBits`,
`cast`, `fromInt` and `toInt` have no rule in `eval` (`gaps`). `convert` and `ofBits` exist for the proofs and the
comparison, and `isZero` has no method in the language. OCP `f8` is another format: its literals are `.error .f8`,
and the type stays refused.

## Literals

`literal (want : Option Width) (raw : String) : Except LiteralError (Width × Nat)`. The text is what the lexer calls
a float, without a sign. A suffix decides the width, then the expected type, and otherwise it is `f64`. The caller
refuses a suffix that is not the expected type. `literal_exact`: the result is the exact decimal value, rounded once
at its own width. Exponents of any size are cheap.

Where a `Rational` is expected, keep `V11Elab.decimal`. There `0.1` is 1/10 and a suffix is an error, as in Rust.

## Values and order

`toV w b` is `V.int (key w b)`, and `ofV w` accepts exactly the values that `toV` gives (`ofV_toV`, `toV_ofV`).

- `toV_inj`: equal values are equal bits. So `-0.0` and `+0.0` are two states, and NaN is one.
- `key_lt`, `key_zeros`, `key_nan`: the key extends `<`, puts `-0.0` just before `+0.0` (`key_eq`), and NaN last. That is
  `totalOrder` on canonical bits, and by `toV_cmp` it is `V.cmp`. `key_order` shows that the bits as unsigned
  integers are in another order: never store them in `V.int`.
- `FloatVal::total_cmp` agrees on every `f16` neighbour and on the pairs of `just parity`. That is observed.

**Sets and keys stay refused.** `V11Elab.ordered` refuses a float in a set element or a map key, nested types
included, and v1 keeps that. The key is what lifting it needs, but the lift is a decision of its own review.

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

1. In `V11Core`, a value of type `.float w` is one that `ofV` accepts. `.float` has no `f16` in the type reader yet.
2. `==` and `!=` are `eq` and `ne` **only when the operands themselves are floats**. Inside a struct, tuple, sequence,
   `Option` or variant the engine compares bits: `(0.0, 1) != (-0.0, 1)` and `Some(nan) == Some(nan)`. `V.same` on
   `toV` does that. A literal pattern compares bits too, so `0.0` does not match `-0.0`. See `equality.spock`.
3. Unary minus is `neg`. `0 - x` is another function: it gives `+0.0` for `+0.0`.
4. Map each `.gap` of `eval` to a gap, never to a fault or a verdict.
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
evaluation) and breaks the rules, the vectors and the codec one at a time. `just parity` builds `rust.rs` against the
crates of this tree and compares bits: all 65,536 `f16` patterns on one argument, every `f16` with eight others, every tie
from `f64` to `f16`, edges and seeded pairs of each width, literals halfway between floats, and texts that are mostly
no literals. A sample, and the example itself, also run in `spock_engine` on machine code and on the VM. It is
observed evidence and never a verdict.
