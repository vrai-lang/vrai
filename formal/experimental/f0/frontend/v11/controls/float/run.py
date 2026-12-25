"""Checks of the floats of v1.1.

    python3 -B run.py controls BUILD OUT LEAN    audit the theorems, and break the sources in turn
    python3 -B run.py parity BUILD OUT LEAN      compare with the Rust crates, bit for bit
    python3 -B run.py owned BASE                 only files of this lane differ from BASE

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The comparison is observed
evidence and never a verdict: no proof reads it. Its requests come from a fixed seed.
"""
import os
import random
import re
import shutil
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from pins import ROOT, owned  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402

LEANFLAGS = ["-j1", "-M8000", "-s262144"]
PROOFS = ["V11Float", "V11FloatRound", "V11FloatWider", "V11FloatLiteral", "V11FloatCodec", "V11FloatOps", "V11FloatOrder",
          "V11FloatVectors", "V11FloatOpVectors", "V11FloatOcp"]
MODULES = [*PROOFS, "V11FloatWire"]
# What each module may import. The JSON reader is in none of them.
IMPORTS = {
    "V11Float": ["V11Value"], "V11FloatRound": ["V11Float"], "V11FloatWider": ["V11FloatRound"],
    "V11FloatLiteral": ["V11FloatWider"], "V11FloatCodec": ["V11FloatWider"],
    "V11FloatOps": ["V11FloatCodec"], "V11FloatOrder": ["V11FloatCodec"],
    "V11FloatVectors": ["V11FloatLiteral", "V11FloatOps", "V11FloatOrder", "V11Core"],
    "V11FloatOpVectors": ["V11FloatVectors"], "V11FloatOcp": ["V11FloatOpVectors"],
    "V11FloatWire": ["V11FloatCodec", "Lean.Data.Json"],
}
BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|partial|opaque|extern|implemented_by"
                    r"|Float32|Float|csimp|reduceBool|trustCompiler|maxRecDepth|set_option)\b")
# The interface for 13C. None of these reaches a machine float or compiled evaluation.
INTERFACE = ["eval", "literal", "encode", "decode", "toV", "ofV", "key", "whole", "convert", "ofBits", "isZero",
             "canonical", "add", "sub", "mul", "neg", "cmp", "div", "rem", "sqrt", "abs", "floor", "ceil", "roundEven",
             "trunc", "toInt", "fromInt", "cast", "minNum", "maxNum", "totalCmp"]
Row = tuple[str, str, str]

# Name, module, text, replacement. Each must stop some module of PROOFS from compiling.
MUTANTS = [
    ("ties go to the odd significand", "V11Float", "Nat.beq r d || Nat.beq (s % 2) 0)", "Nat.beq r d || Nat.beq (s % 2) 1)"),
    ("ties go away from zero", "V11Float", "(!Nat.beq r d || Nat.beq (s % 2) 0)", "!Nat.beq r d"),
    ("ties go toward zero", "V11Float", "Nat.ble r d && (!Nat.beq r d || Nat.beq (s % 2) 0)", "Nat.ble r d"),
    ("rounding truncates", "V11Float", "Nat.beq r d || Nat.beq (s % 2) 0) then s else s + 1", "Nat.beq r d || Nat.beq (s % 2) 0) then s else s"),
    ("a large result does not overflow", "V11Float", "clip w neg (e * 2 ^ w.frac + s)", "signed w neg (e * 2 ^ w.frac + s)"),
    ("overflow gives the largest number", "V11Float", "then signed w neg m else w.big neg", "then signed w neg m else signed w neg (w.inf - 1)"),
    ("the subnormals have one exponent less", "V11Float", "| .f32 => 149", "| .f32 => 150"),
    ("another NaN is canonical", "V11Float", "w.inf + 2 ^ (w.frac - 1)", "w.inf + 1"),
    ("f8 overflows below zero to 0xFF", "V11Float", "signed w neg w.inf else w.nan", "signed w neg w.inf else signed w neg w.nan"),
    ("f8 has an infinity", "V11Float", "| .f8 => false | .f16", "| .f8 => true | .f16"),
    ("f8 has no 448", "V11Float", "def inf : Width → Nat | .f8 => 0x7F", "def inf : Width → Nat | .f8 => 0x7E"),
    ("f8 ends at 240 as in the standard", "V11Float", "def inf : Width → Nat | .f8 => 0x7F", "def inf : Width → Nat | .f8 => 0x78"),
    ("f8 has a bias of 8", "V11Float", "| .f8 => 9", "| .f8 => 10"),
    ("f8 has another NaN", "V11Float", "def nan : Width → Nat | .f8 => 0x7F", "def nan : Width → Nat | .f8 => 0xFF"),
    ("465 is 448", "V11FloatOcp", "to .f32 .f8 0x43E88000 0x7F", "to .f32 .f8 0x43E88000 0x7E"),
    ("-465 is 0xFF", "V11FloatOcp", "to .f64 .f8 0xC07D100000000000 0x7F", "to .f64 .f8 0xC07D100000000000 0xFF"),
    ("a zero loses its sign", "V11Float", "| .ofNat 0 => signed w neg 0", "| .ofNat 0 => signed w false 0"),
    ("a sum that cancels is negative", "V11Float", "ofUnits w (a && b)", "ofUnits w (a || b)"),
    ("infinity less infinity is infinity", "V11Float", "if a == b then w.big a else w.nan", "w.big a"),
    ("zero times infinity is infinity", "V11Float", "    if Nat.beq s 0 then w.nan else w.big", "    if Nat.beq s 0 then w.inf else w.big"),
    ("a product has the sign of its first factor", "V11Float", "round w (a != b) (s * 2 ^ e * (t", "round w a (s * 2 ^ e * (t"),
    ("a difference is a sum", "V11Float", "(unpack w a).add w (unpack w b).neg", "(unpack w a).add w (unpack w b)"),
    ("NaN equals NaN", "V11Float", "| .nan, _ | _, .nan => none", "| .nan, .nan => some .eq | .nan, _ | _, .nan => none"),
    ("NaN is less than anything", "V11Float", "| .nan, _ | _, .nan => none", "| .nan, _ | _, .nan => some .lt"),
    ("the infinities are swapped", "V11Float", "some (bcmp b a)", "some (bcmp a b)"),
    ("<= is <", "V11Float", "| some .lt | some .eq => true", "| some .lt => true"),
    ("division is multiplication", "V11Float", "float (div w a b)", "float (mul w a b)"),
    ("a quotient is upside down", "V11Float", "(s * 2 ^ e * 2 ^ w.unit) (t * 2 ^ f)", "(t * 2 ^ f * 2 ^ w.unit) (s * 2 ^ e)"),
    ("a number over zero is NaN", "V11Float", "then w.nan else w.big (a != b)\n    else round", "then w.nan else w.nan\n    else round"),
    ("zero over zero is infinite", "V11Float", "if Nat.beq t 0 then if Nat.beq s 0 then w.nan else", "if Nat.beq t 0 then"),
    ("infinity over infinity is a number", "V11Float", "| .nan, _ | _, .nan | .inf _, .inf _ => w.nan\n  | .inf a, .fin b _ _ => w.big (a != b)",
     "| .nan, _ | _, .nan => w.nan\n  | .inf a, .inf b | .inf a, .fin b _ _ => w.big (a != b)"),
    ("a number over infinity has no sign", "V11Float", "=> signed w (a != b) 0", "=> signed w (a && !b && b) 0"),
    ("a remainder is never negative", "V11Float", ".tmod", ".emod"),
    ("a zero remainder has the sign of the divisor", "V11Float", "ofUnits w a ((units", "ofUnits w b ((units"),
    ("a remainder by infinity is NaN", "V11Float", ".inf _ => pack w (.fin a e s)", ".inf _ => w.nan"),
    ("a remainder by zero is the dividend", "V11Float", "if Nat.beq t 0 then w.nan else ofUnits", "if Nat.beq t 0 then pack w (.fin a e s) else ofUnits"),
    ("a root is cut", "V11Float", "Nat.beq (4 * n) (m * m) || Nat.beq (s % 2) 0) then s else s + 1", "Nat.beq (4 * n) (m * m) || Nat.beq (s % 2) 0) then s else s"),
    ("a root is compared with the next number", "V11Float", "let m := (2 * s + 1) * 2 ^ e", "let m := (2 * s + 2) * 2 ^ e"),
    ("a root has one digit less", "V11Float", "root (w.frac + 1)", "root w.frac"),
    ("the root of -0.0 is +0.0", "V11Float", "then signed w n 0 else if n", "then 0 else if n"),
    ("a negative number has a root", "V11Float", "signed w n 0 else if n then w.nan else", "signed w n 0 else"),
    ("floor goes toward zero", "V11Float", "| .down => neg && !Nat.beq r 0", "| .down => false"),
    ("ceil goes toward zero", "V11Float", "| .up => !neg && !Nat.beq r 0", "| .up => false"),
    ("round goes away from zero on a tie", "V11Float", "Nat.beq (2 * r) d && Nat.beq (q % 2) 1", "Nat.beq (2 * r) d"),
    ("round goes toward zero on a tie", "V11Float", "Nat.blt d (2 * r) || Nat.beq (2 * r) d && Nat.beq (q % 2) 1", "Nat.blt d (2 * r)"),
    ("trunc goes away from zero", "V11Float", "| .zero => false", "| .zero => !Nat.beq r 0"),
    ("toInt takes 2^63", "V11Float", "else if Nat.blt q (2 ^ 63)", "else if Nat.ble q (2 ^ 63)"),
    ("toInt refuses -2^63", "V11Float", "if n then if Nat.ble q", "if n then if Nat.blt q"),
    ("toInt of infinity is a number", "V11Float", "| _ => .error .notFinite", "| .inf _ => .ok 0\n  | _ => .error .notFinite"),
    ("toInt has one error", "V11Float", "| _ => .error .notFinite", "| _ => .error .range"),
    ("an integer reaches f32 through f64", "V11Float", "| .f8 | .f16 => true | .f32 | .f64 => false", "| .f8 | .f16 | .f32 => true | .f64 => false"),
    ("a cast keeps the bits", "V11Float", "then a else convert v w a", "then a else a"),
    ("min keeps a NaN", "V11Float", "(a b : Nat) : Nat :=\n  if isNaN w a then b else if isNaN w b then a\n  else if lt", "(a b : Nat) : Nat :=\n  if isNaN w a then a else if isNaN w b then b\n  else if lt"),
    ("max keeps a NaN", "V11Float", "(a b : Nat) : Nat :=\n  if isNaN w a then b else if isNaN w b then a\n  else if gt", "(a b : Nat) : Nat :=\n  if isNaN w a then a else if isNaN w b then b\n  else if gt"),
    ("min takes the second zero", "V11Float", "lt w a b || eq w a b && Nat.ble w.sign a then", "lt w a b then"),
    ("max takes the second zero", "V11Float", "gt w a b || eq w a b && !Nat.ble w.sign a then", "gt w a b then"),
    ("min is max", "V11Float", "float (minNum w a b)", "float (maxNum w a b)"),
    ("totalEq is ==", "V11Float", "bool (Nat.beq a b)", "bool (eq w a b)"),
    ("abs changes the sign", "V11Float", "| .fin _ e s => .fin false e s", "| .fin n e s => .fin (!n) e s"),
    ("fromBits keeps a payload", "V11Float", "float (ofBits w a)", "float a"),
    ("toBits has always 64 bits", "V11Float", ".val (.bits w.bits a)", ".val (.bits 64 a)"),
    ("a call is not checked for its kinds", "V11Float", "if as.map Val.kind = o.takes w ∧ as.all", "if as.all"),
    ("a call is not checked for its values", "V11Float", " ∧ as.all Val.ok = true then", " then"),
    ("the engine orders floats by their bits", "V11FloatOrder", "| .float w a, .float _ b => totalCmp w a b", "| .float _ a, .float _ b => ncmp a b"),
    ("the word of Rust flips its sign", "V11FloatOrder", "  x ^^^ (x.sshiftRight 63 >>> 1)", "  x ^^^ x.sshiftRight 63"),
    ("a float is stored as its bits", "V11FloatOrder", "| .float w b => Ieee.toV w b", "| .float _ b => .int b"),
    ("a literal is f32 by default", "V11FloatLiteral", "want.getD .f64", "want.getD .f32"),
    ("the expected type beats the suffix", "V11FloatLiteral", "| .of w => .ok (w, d.float w)",
     "| .of v => let w := want.getD v; .ok (w, d.float w)"),
    ("f8 is read as f16", "V11FloatLiteral", "some (.of .f8)", "some (.of .f16)"),
    ("the places are not counted", "V11FloatLiteral", "e.getD 0 - Int.ofNat places", "e.getD 0"),
    ("a large exponent is too soon infinite", "V11FloatLiteral", "Nat.ble (2 ^ w.expo) k", "Nat.ble w.expo k"),
    ("a small exponent is too soon zero", "V11FloatLiteral", "Nat.ble (d.digits.log2 + w.unit + 1) k", "Nat.ble w.frac k"),
    ("digits alone are a float", "V11FloatLiteral", "if Nat.beq places 0 && e.isNone && suffix = .none then none", "if false then none"),
    ("values are ordered by their bits", "V11FloatCodec", "if Nat.ble w.sign b then .negSucc (b - w.sign) else .ofNat b", ".ofNat b"),
    ("the wire drops the width", "V11FloatCodec", "if !Nat.beq x.width w.bits then .error .width\n  else if", "if"),
    ("the wire takes any NaN", "V11FloatCodec", "isNaN w x.bits && !Nat.beq x.bits w.nan", "false"),
    ("the wire repairs a NaN", "V11FloatCodec", "  else .ok x.bits", "  else .ok (ofBits w x.bits)"),
    ("the wire takes too many bits", "V11FloatCodec", "else if !Nat.blt x.bits (2 ^ w.bits) then .error .range\n", ""),
    ("the wire loses the sign of a zero", "V11FloatCodec", "⟨w.bits, b⟩", "⟨w.bits, if isZero w b then 0 else b⟩"),
    ("the last sum of f32 is 1", "V11FloatVectors", "0x3F666668, 0x3F800001]", "0x3F666668, 0x3F800000]"),
    ("f16 is finite after twelve steps", "V11FloatVectors", "0x7800,\n     0x7C00, 0x7E00", "0x7800,\n     0x7BFF, 0x7E00"),
    ("infinity less infinity is another NaN", "V11FloatVectors", "sub .f16 0x7C00 0x7C00 = 0x7E00", "sub .f16 0x7C00 0x7C00 = 0xFE00"),
    ("f32 fails a step earlier", "V11FloatVectors", "List.replicate 10 true ++ [false]", "List.replicate 9 true ++ [false, true]"),
]


def lean(d: Path, lib: Path, name: str, strict: bool = True) -> tuple[int, str]:
    """A timeout stops the run and is never a failure that a control looks for."""
    r = subprocess.run([LEAN, *LEANFLAGS, f"-DwarningAsError={str(strict).lower()}", "-o", f"{name}.olean", f"{name}.lean"], cwd=d, capture_output=True,
                       text=True, timeout=1800, env=dict(os.environ, LEAN_PATH=f"{d}:{lib}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def code(text: str) -> str:
    """The text without comments."""
    return re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))


# ---------------------------------------------------------------- audit and mutants

AUDIT = """import V11FloatOcp
import V11Audit
open Lean F0029.B0.V1.Inventory

/-- No machine float and no compiled evaluation is reachable, from the statement or the proof. -/
def noMachine (root : Name) : Inspect Unit := do
  for n in (← constants (← getEnv) root).toList do
    for banned in [`Float, `Float32, `floatSpec, `float32Spec, `FloatSpec, `Lean.ofReduceBool, `Lean.ofReduceNat,
        `Lean.trustCompiler, `Lean.reduceBool, `Lean.reduceNat] do
      if banned.isPrefixOf n then throwError "{root} reaches {n}"
  logInfo m!"MACHINE {root}: none"

"""


def audits() -> list[Row]:
    rows = []
    for module in MODULES:
        text = (LANE / f"{module}.lean").read_text()
        found = sorted({m.group(1) for m in BANNED.finditer(code(text))})
        rows.append((f"words: {module}", "FAILED" if found else "ok", ", ".join(found) or "no banned word"))
        imports = re.findall(r"^import ([\w.]+)$", text, re.M)
        rows.append((f"imports: {module}", "ok" if imports == IMPORTS[module] else "FAILED", " ".join(imports)))
    d = OUT / "audit"
    d.mkdir()
    names = [n for m in PROOFS for n in re.findall(r"^theorem (\w+)", (LANE / f"{m}.lean").read_text(), re.M)]
    if len(set(names)) != len(names) or any("private theorem" in (LANE / f"{m}.lean").read_text() for m in PROOFS):
        raise SystemExit("a theorem would escape the audit")
    text = AUDIT + "".join(f'#eval auditRoot ``F0.V11.Ieee.{n} [] "{n}"\n#eval noMachine ``F0.V11.Ieee.{n}\n' for n in names)
    text += "".join(f"#eval noMachine ``F0.V11.Ieee.{n}\n" for n in INTERFACE)
    (d / "Audit.lean").write_text(text)
    status, out = lean(d, BUILD / "lib", "Audit")
    flat = " ".join(out.split())
    clean = set(re.findall(r"AUDIT F0\.V11\.Ieee\.(\w+): axioms \[[^\]]*\], legacy 0/0, search 0/0", flat))
    none = set(re.findall(r"MACHINE F0\.V11\.Ieee\.(\w+): none", flat))
    axioms = {a for found in re.findall(r"axioms \[([^\]]*)\]", flat) for a in found.split(", ") if a}
    rows += [(f"audit: {n}", "ok" if status == 0 and n in clean and n in none else "FAILED", "audited") for n in names]
    rows += [(f"interface: {n}", "ok" if status == 0 and n in none else "FAILED", "audited") for n in INTERFACE]
    rows.append(("axioms", "ok" if axioms <= {"propext", "Classical.choice", "Quot.sound"} else "FAILED", " ".join(sorted(axioms))))
    if status:
        print(out[:3000])
    # The audit itself notices what it is there for.
    for name, body in (("compiled", "theorem bad : 1 + 1 = 2 := by native_decide"),
                       ("machine", "theorem bad : (1.0 : Float) = (1.0 : Float) := rfl"),
                       ("axiom", "axiom extra : 1 = 2\ntheorem bad : 1 = 2 := extra")):
        (d / f"Bad{name}.lean").write_text(body + "\n")
        status, _ = lean(d, BUILD / "lib", f"Bad{name}")
        (d / f"Audit{name}.lean").write_text(AUDIT.replace("import V11Audit", f"import V11Audit\nimport Bad{name}")
                                             + '#eval auditRoot ``bad [] "bad"\n#eval noMachine ``bad\n')
        caught, out = lean(d, BUILD / "lib", f"Audit{name}")
        good = status == 0 and caught and ("unexpected axiom" in out or "reaches" in out)
        rows.append((f"audit refuses: {name}", "ok" if good else "FAILED", out.strip().splitlines()[0][-120:] if out else ""))
    return rows


def mutant(spec: tuple[str, str, str, str]) -> Row:
    name, module, old, new = spec
    d = OUT / "mutants" / re.sub(r"\W+", "_", name)
    d.mkdir(parents=True)
    for m in PROOFS[PROOFS.index(module):]:
        text = (LANE / f"{m}.lean").read_text()
        if m == module:
            if text.count(old) != 1:
                return name, "FAILED", f"{text.count(old)} places have {old!r}"
            text = text.replace(old, new)
        (d / f"{m}.lean").write_text(text)
        # A name that a mutant no longer uses is only a warning.
        status, out = lean(d, BUILD / "lib", m, strict=False)
        if status:
            line = re.search(r"\.lean:(\d+):\d+: error", out)
            before = text.splitlines()[:int(line.group(1))] if line else []
            at = next((x.split()[1] for x in reversed(before) if x.startswith("theorem ")), None)
            # A definition that no longer compiles would show nothing.
            return name, "ok" if at else "FAILED", f"{m}.{at}" if at else out[:200]
    return name, "FAILED", "every theorem still holds"


# ---------------------------------------------------------------- requests

FRAC, EXPO = {8: 3, 16: 10, 32: 23, 64: 52}, {8: 4, 16: 5, 32: 8, 64: 11}
WIDTHS = (8, 16, 32, 64)
BINARY = ["add", "sub", "mul", "div", "rem", "min", "max"]
COMPARE = ["eq", "ne", "lt", "le", "gt", "ge", "order", "totalEq"]
WHOLE = ["floor", "ceil", "round", "trunc", "toInt"]
CASTS = {f"to{w}": w for w in WIDTHS}
UNARY = ["neg", "abs", "sqrt", *WHOLE, "isNaN", "isInfinite", "isFinite", "isZero", "toBits", "fromBits", *CASTS]


def limits(w: int) -> tuple[int, int, int]:
    """The sign bit, the first magnitude that is no number, and the canonical NaN."""
    if w == 8:
        return 0x80, 0x7F, 0x7F
    inf = ((1 << EXPO[w]) - 1) << FRAC[w]
    return 1 << (w - 1), inf, inf | 1 << (FRAC[w] - 1)


def exact(w: int, bits: int) -> Fraction:
    """The magnitude of finite bits, by the standard and not by the Lean text."""
    e, f = (bits >> FRAC[w]) % (1 << EXPO[w]), bits % (1 << FRAC[w])
    bias = (1 << (EXPO[w] - 1)) - 1
    return Fraction(f if e == 0 else f + (1 << FRAC[w])) * Fraction(2) ** (max(e, 1) - bias - FRAC[w])


def nearest(w: int, x: Fraction) -> int:
    """The bits of the largest float at or below a positive number."""
    lo, hi = 0, limits(w)[1] - 1
    while lo < hi:
        middle = (lo + hi + 1) // 2
        lo, hi = (middle, hi) if exact(w, middle) <= x else (lo, middle - 1)
    return lo


def near(w: int, x: Fraction) -> list[int]:
    b = nearest(w, x)
    return [y for y in range(b - 1, b + 3) if 0 <= y <= limits(w)[1]]


def halves(rng: random.Random, w: int, n: int) -> list[str]:
    """Arguments whose result is close to halfway: roots of squares, quotients and whole numbers."""
    sign, inf, _ = limits(w)
    out = []
    for _ in range(n):
        s = rng.randrange(inf // 2 - (inf >> 3), inf // 2 + (inf >> 3))
        middle = (exact(w, s) + exact(w, s + 1)) / 2
        out += [f"sqrt\t{w}\t{a:x}" for a in near(w, middle ** 2)]
        b = rng.randrange(inf // 2 - (inf >> 3), inf // 2 + (inf >> 3))
        out += [f"div\t{w}\t{a:x}\t{b | rng.choice((0, sign)):x}" for a in near(w, middle * exact(w, b))]
        # A quotient that is a tie has to be subnormal.
        k = rng.randrange(1, min(FRAC[w], 20))
        two = ((1 << (EXPO[w] - 1)) - 1 + k) << FRAC[w]
        out.append(f"div\t{w}\t{rng.randrange(1 << FRAC[w]):x}\t{two:x}")
        half = Fraction(2 * rng.randrange(1 << rng.randrange(1, FRAC[w] + 1)) + 1, 2)
        out += [f"{op}\t{w}\t{a | s:x}" for a in near(w, half) for s in (0, sign) for op in WHOLE]
    return out


def ints(rng: random.Random, w: int, n: int) -> list[str]:
    """Every length of `Int`, halfway between two floats of the width and beside it, and the limits."""
    top, p = (1 << 63) - 1, FRAC[w] + 1
    found = {0, top, top - 1, top - 511, top - 512, top - 513}
    for k in range(64):
        found |= {(1 << k) + d for d in (-1, 0, 1)}
    for _ in range(n):
        k = rng.randrange(1, 64)
        x = rng.randrange(1 << (k - 1), 1 << k)
        found.add(x)
        for q in {p, 11, 24, 53}:
            if k > q:
                tie = (x >> (k - q) << (k - q)) + (1 << (k - q - 1))
                found |= {tie - 1, tie, tie + 1}
    out = {s * x for x in found for s in (1, -1)} | {-top - 1}
    return [f"fromInt\t{w}\t{x}" for x in sorted(out) if -top - 1 <= x <= top]


def power(x: Fraction) -> int:
    """The largest power of two at or below."""
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e - (Fraction(2) ** e > x)


def edges(w: int) -> list[int]:
    sign, inf, nan = limits(w)
    p, one = 1 << FRAC[w], ((1 << (EXPO[w] - 1)) - 1) << FRAC[w]
    half_ulp = one - (FRAC[w] + 1) * p
    top_half = inf - (FRAC[w] + 2) * p
    small = [0, 1, 2, 3, p // 2, p - 1, p, p + 1, 2 * p - 1, 2 * p, half_ulp - 1, half_ulp, half_ulp + 1,
             one - p, one - 1, one, one + 1, one + 2, one + p // 2, one + p - 1, one + p,
             top_half - 1, top_half, inf - p, inf - 2, inf - 1, inf]
    if w > 16:
        # The limits of `Int`.
        end = ((1 << (EXPO[w] - 1)) - 1 + 63) << FRAC[w]
        small += [end - 1, end, end + 1]
    return [*small, *(sign | x for x in small), nan]


def pairs(rng: random.Random, w: int, n: int) -> list[tuple[int, int]]:
    """Any bits, near exponents for ties and cancellation, short significands, and products near a limit."""
    sign, inf, nan = limits(w)
    f, top, out = FRAC[w], (1 << EXPO[w]) - 2, []
    bias = (1 << (EXPO[w] - 1)) - 1

    def make(e: int, sig: int) -> int:
        return rng.choice((0, sign)) | min(max(e, 0), top) << f | sig

    def short() -> int:
        keep = rng.randrange(f + 1)
        return rng.randrange(1 << keep) << (f - keep) if keep else 0

    for i in range(n):
        if i % 4 == 0:
            a, b = rng.randrange(1 << w), rng.randrange(1 << w)
        elif i % 4 == 1:
            e = rng.randint(0, top)
            a, b = make(e, rng.randrange(1 << f)), make(e + rng.randint(-f - 3, f + 3), rng.randrange(1 << f))
        elif i % 4 == 2:
            e = rng.randint(0, top)
            a, b = make(e, short()), make(e + rng.randint(-f - 3, f + 3), short())
        else:
            e = rng.randint(0, top)
            limit = rng.choice((bias - e + rng.randint(-f - 3, 3), 3 * bias - e + rng.randint(-3, 3)))
            a, b = make(e, rng.choice((short(), rng.randrange(1 << f)))), make(limit, short())
        out.append(tuple(nan if x % sign > inf else x for x in (a, b)))
    return out


def decimal(x: Fraction, more: int = 0, nudge: int = 0) -> str:
    """A fraction whose denominator is a power of two, written out in full, and a last digit moved."""
    k = x.denominator.bit_length() - 1
    n, k = x.numerator * 5 ** k * 10 ** more + nudge, k + more
    digits = str(n).rjust(k + 1, "0")
    return f"{digits[:len(digits) - k]}.{digits[len(digits) - k:] or '0'}"


def numbers(rng: random.Random, w: int, n: int) -> list[str]:
    """Literals halfway between two floats, just beside, and short ones as people write them."""
    _, inf, _ = limits(w)
    out = []
    for i in range(n):
        if i % 2:
            lo = rng.randrange(inf - 1) if i % 4 == 1 else rng.randrange(4 << FRAC[w])
            middle = (exact(w, lo) + exact(w, lo + 1)) / 2
            out.append(decimal(middle, *rng.choice(((0, 0), (9, 1), (9, -1)))))
        else:
            text = "_".join(str(rng.randrange(10 ** rng.randint(1, 9))) for _ in range(rng.randint(1, 2)))
            if rng.random() < 0.8:
                text += "." + str(rng.randrange(10 ** rng.randint(1, 20))).rjust(rng.randint(1, 20), "0")
            if "." not in text or rng.random() < 0.7:
                text += rng.choice("eE") + rng.choice(("", "+", "-")) + str(rng.randrange(1 << (EXPO[w] - 1)) // 3)
            out.append(text)
    return [f"lit\t{rng.choice(('-', '8', '16', '32', '64'))}\t{x}f{w}" if rng.random() < 0.5 else f"lit\t{w}\t{x}" for x in out]


def signed(rng: random.Random, w: int, n: int) -> list[str]:
    """Literals for a sign, around the limit of the width and beyond it."""
    last = exact(w, limits(w)[1] - 1)
    step = last - exact(w, limits(w)[1] - 2)
    out = [decimal(last + step * Fraction(k, 32) + (Fraction(d, 1 << 20) if w == 8 else 0)) for k in range(-32, 97) for d in (-1, 0, 1)]
    return out + [x.split("\t")[2].removesuffix(f"f{w}") for x in numbers(rng, w, n)] + (["465.0", "500.0", "1e9"] if w == 8 else [])


def garbage(rng: random.Random, n: int) -> list[str]:
    """Texts over the characters of a literal, most of which are none."""
    return ["lit\t-\t" + "".join(rng.choice("0123.e+-_f1632648") for _ in range(rng.randint(1, 8))) for _ in range(n)]


def requests() -> dict[str, list[str]]:
    rng = random.Random(754)
    groups: dict[str, list[str]] = {}
    for w in WIDTHS:
        groups[f"f{w} close to halfway"] = halves(rng, w, 3000)
        groups[f"f{w} from an integer"] = ints(rng, w, 4000)
        groups[f"f{w} constants"] = [f"{op}\t{w}" for op in ("nan", "inf", "negInf")]
        groups[f"f{w} literals"] = numbers(rng, w, 6000)
        groups[f"f{w} literals with a sign"] = [f"signed\t{w}\t-{x}f{w}" for x in signed(rng, w, 1500)]
    # Every encoding of f8, also the NaN with a sign, and every pair of two.
    groups["f8 every float"] = [f"{op}\t8\t{a:x}" for a in range(256) for op in UNARY]
    groups["f8 every pair"] = [f"{op}\t8\t{a:x}\t{b:x}" for a in range(256) for b in range(256) for op in BINARY + COMPARE]
    # Every tie of a conversion to f8, and what is on either side: the last is 464, the next too large.
    for v in (16, 32, 64):
        middles = [nearest(v, (exact(8, lo) + (exact(8, lo + 1) if lo < 126 else Fraction(480))) / 2) for lo in range(127)]
        beyond = [nearest(v, Fraction(x)) for x in (465, 479, 480, 481, 496, 500, 512, 65504)]
        groups[f"f{v} to f8, every tie"] = [
            f"to8\t{v}\t{s | m + d:x}" for m in [*middles, *beyond] for d in (-1, 0, 1) for s in (0, 1 << (v - 1))]
    for w in WIDTHS[1:]:
        e = edges(w)
        two = [(a, b) for a in e for b in e]
        groups[f"f{w} edges"] = [f"{op}\t{w}\t{a:x}\t{b:x}" for a, b in two for op in BINARY + COMPARE]
        groups[f"f{w} pairs"] = [f"{op}\t{w}\t{a:x}\t{b:x}" for a, b in pairs(rng, w, 60000) for op in BINARY]
        groups[f"f{w} comparisons"] = [f"{op}\t{w}\t{a:x}\t{b:x}" for a, b in pairs(rng, w, 10000) for op in COMPARE]
        raw = range(1 << 16) if w == 16 else [*e, *(rng.randrange(1 << w) for _ in range(20000)),
                                              *(limits(w)[1] + rng.randrange(1 << FRAC[w]) for _ in range(2000))]
        groups[f"f{w} one argument"] = [f"{op}\t{w}\t{a:x}" for a in raw for op in UNARY]
    sign, inf, nan = limits(16)
    partners = [1, 0x03FF, 0x1000, 0x3800, 0x3C01, 0x3E00, 0x4BFF, 0x7BFF]
    groups["f16 every float with eight others"] = [
        f"{op}\t16\t{a:x}\t{b:x}" for a in range(1 << 16) if a % sign <= inf or a == nan for b in partners for op in BINARY]
    line = [sign | m for m in range(inf, -1, -1)] + [*range(inf + 1), nan]
    groups["f16 every neighbour in order"] = [f"order\t16\t{a:x}\t{b:x}" for a, b in zip(line, line[1:])]
    # Every tie of a conversion to f16, and the f64 on either side.
    middles = []
    for lo in range(inf):
        x = (exact(16, lo) + (exact(16, lo + 1) if lo + 1 < inf else Fraction(65536))) / 2
        e = power(x)
        middles.append((e + 1023 << 52) + int((x / Fraction(2) ** e - 1) * (1 << 52)))
    groups["f64 to f16, every tie"] = [f"to16\t64\t{s | m + d:x}" for m in middles for d in (-1, 0, 1) for s in (0, 1 << 63)]
    # The same for f32, from a sample.
    middles = [(exact(32, lo) + exact(32, lo + 1)) / 2 for lo in [rng.randrange(limits(32)[1] - 1) for _ in range(20000)]]
    ties = [(e + 1023 << 52) + int((x / Fraction(2) ** e - 1) * (1 << 52)) for x in middles for e in [power(x)]]
    groups["f64 to f32, ties"] = [f"to32\t64\t{s | m + d:x}" for m in ties for d in (-1, 0, 1) for s in (0, 1 << 63)]
    groups["texts"] = garbage(rng, 40000)
    return groups


# ---------------------------------------------------------------- the comparison

DRIFT = ROOT / "spock/examples/fp_drift_vs_rational.spock"


def rust() -> Path:
    """Build rust.rs against the crates of this tree, with the versions of their lock file."""
    d = OUT / "rust"
    d.mkdir()
    crates = ROOT / "spock/crates"
    deps = "".join(f'{c} = {{ path = "{crates / c}" }}\n' for c in ("spock_engine", "spock_ir", "spock_syntax", "spock_types"))
    (d / "Cargo.toml").write_text(f"""[package]
name = "float_parity"
version = "0.0.0"
edition = "2024"

[[bin]]
name = "float_parity"
path = "{HERE / 'rust.rs'}"

[dependencies]
{deps}
[workspace]
""")
    (d / "Cargo.lock").write_bytes((ROOT / "spock/Cargo.lock").read_bytes())
    target = Path(os.environ.get("CARGO_TARGET_DIR", d / "target")).resolve()
    with (d / "build.log").open("wb") as log:
        jobs = str(limited(os.cpu_count() or 1))
        subprocess.run(["cargo", "build", "--release", "--jobs", jobs, "--target-dir", target], cwd=d, check=True, stdout=log, stderr=log)
    return target / "release/float_parity"


def run_lean(*args: str) -> list[str]:
    return subprocess.run([LEAN, "--run", HERE / "FloatRun.lean", *args], check=True, capture_output=True, text=True,
                          timeout=3600, env=dict(os.environ, LEAN_PATH=str(BUILD / "lib"))).stdout.splitlines()


def compare(binary: Path) -> tuple[list[Row], list[tuple[str, str]]]:
    rows, some = [], []
    d = OUT / "requests"
    d.mkdir()

    def both(name: str, lines: list[str]) -> list[tuple[str, str, str]]:
        """Each request with the answer of Lean and of Rust."""
        stem = re.sub(r"\W+", "_", name)
        size = 60000
        parts = [lines[i:i + size] for i in range(0, len(lines), size)]

        def one(i: int) -> list[tuple[str, str, str]]:
            ask = d / f"{stem}.{i}.txt"
            ask.write_text("\n".join(parts[i]) + "\n")
            run_lean(str(ask), str(ask.with_suffix(".lean.txt")))
            subprocess.run([binary, "ir", ask, ask.with_suffix(".rust.txt")], check=True)
            ours, theirs = (ask.with_suffix(f".{x}.txt").read_text().splitlines() for x in ("lean", "rust"))
            if not len(ours) == len(theirs) == len(parts[i]):
                raise SystemExit(f"{name}: an answer is missing")
            return list(zip(parts[i], ours, theirs))

        with ThreadPoolExecutor(limited(8)) as pool:
            return [x for part in pool.map(one, range(len(parts))) for x in part]

    # The tables of the kernel, with their written results.
    table = [x.split("|") for x in run_lean("tables")]
    answers = both("tables", [x[0] for x in table])
    bad = [(q, want, a, b) for (q, want), (_, a, b) in zip(table, answers) if not want == a == b]
    rows.append(("tables", "FAILED" if bad else "ok", f"{len(table)} rows, {len(bad)} differ {bad[:3] or ''}"))
    some += [(q, a) for q, a, _ in answers]

    total = 0
    rng = random.Random(1985)
    for name, lines in requests().items():
        answers = both(name, lines)
        bad = [x for x in answers if x[1] != x[2] or x[1] == "unknown"]
        kinds = Counter("refused" if a == "error" else "read" for q, a, _ in answers if q.startswith("lit"))
        total += len(answers)
        rows.append((name, "FAILED" if bad else "ok", f"{len(answers)} requests, {len(bad)} differ {dict(kinds) or ''} {bad[:3] or ''}"))
        some += [(q, a) for q, a, _ in rng.sample(answers, min(150, len(answers)))]
    rows.append(("requests", "ok", f"{total} compared"))
    return rows, some


# What `toInt` answers, and what the engine says.
FAULTS = {"not finite": "cannot convert non-finite", "out of range": "does not fit in Int"}


def integer(text: str) -> str:
    """A term of Spock, which has no literal for the smallest `Int`."""
    return f"(-{(1 << 63) - 1} - 1)" if int(text) == -1 << 63 else f"({text})"


def faults(some: list[tuple[str, str]]) -> tuple[str, list[tuple[str, str]]]:
    """One model for each error, since a model stops at its first, and what each should say."""
    text, wanted = "", []
    seen: Counter[tuple[str, str]] = Counter()
    for q, a in some:
        op, w, *args = q.split("\t")
        if op == "toInt" and a in FAULTS and seen[w, a] < 3:
            seen[w, a] += 1
            name = f"fault{len(wanted)}"
            text += (f"fn {name}_of(a: u{w}) -> Bool {{ f{w}::from_bits(a).to_int() == 0 }}\n"
                     f"fn {name}_is() -> Bool {{ {name}_of({int(args[0], 16)}u{w}) }}\n"
                     f"model {name} {{\n    assumptions = [{name}_is];\n}}\n")
            wanted.append((name, FAULTS[a]))
    return text, wanted


def source(some: list[tuple[str, str]]) -> tuple[str, int]:
    """A model whose assumptions are the given answers. Each value passes through a parameter."""
    text, calls = "", []
    signs = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%",
             "eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
    methods = {"isNaN": "is_nan", "isInfinite": "is_infinite", "isFinite": "is_finite"}
    for w in WIDTHS:
        x, y = f"f{w}::from_bits(a)", f"f{w}::from_bits(b)"
        for op in BINARY + ["eq", "ne", "lt", "le", "gt", "ge", "totalEq"]:
            term = f"({x} {signs[op]} {y})" if op in signs else f"{x}.{'total_eq' if op == 'totalEq' else op}({y})"
            body, ty = (f"{term}.to_bits() == c", f"u{w}") if op in BINARY else (f"{term} == c", "Bool")
            text += f"fn {op.lower()}{w}(a: u{w}, b: u{w}, c: {ty}) -> Bool {{ {body} }}\n"
        for op, method in methods.items():
            text += f"fn {op.lower()}{w}(a: u{w}, c: Bool) -> Bool {{ {x}.{method}() == c }}\n"
        for op, term in {"neg": f"(-{x})", "toBits": x, "fromBits": x,
                         **{op: f"{x}.{op}()" for op in ("abs", "sqrt", "floor", "ceil", "round", "trunc")}}.items():
            text += f"fn {op.lower()}{w}(a: u{w}, c: u{w}) -> Bool {{ {term}.to_bits() == c }}\n"
        text += f"fn toint{w}(a: u{w}, c: Int) -> Bool {{ {x}.to_int() == c }}\n"
        text += f"fn fromint{w}(a: Int, c: u{w}) -> Bool {{ f{w}::from_int(a).to_bits() == c }}\n"
        for op, v in CASTS.items():
            text += f"fn {op}_{w}(a: u{w}, c: u{v}) -> Bool {{ {x}.to_f{v}().to_bits() == c }}\n"
    for q, a in some:
        op, w, *args = q.split("\t")
        if op in ("isZero", "order", "nan", "inf", "negInf") or a in ("error", *FAULTS):
            continue
        if op == "signed":
            v, bits = a.split()
            calls.append(f"(-({args[0][1:]})).to_bits() == {int(bits, 16)}u{v}")
            continue
        if op == "lit":
            v, bits = a.split()
            if re.search(r"f\d+$", args[0]):
                calls.append(f"({args[0]}).to_bits() == {int(bits, 16)}u{v}")
            continue
        given = [integer(x) if op == "fromInt" else f"{int(x, 16)}u{w}" for x in args]
        result = a if a in ("true", "false") else integer(a) if op == "toInt" else f"{int(a, 16)}u{CASTS.get(op, w)}"
        name = f"{op}_{w}" if op in CASTS else f"{op.lower()}{w}"
        calls.append(f"{name}({', '.join([*given, result])})")
    parts = [calls[i:i + 20] for i in range(0, len(calls), 20)]
    for i, part in enumerate(parts):
        text += f"fn part{i}() -> Bool {{\n    " + "\n    && ".join(part) + "\n}\n"
    listed = ", ".join(f"part{i}" for i in range(len(parts)))
    return text + f"model vectors {{\n    assumptions = [{listed}];\n}}\n", len(calls)


def engine(binary: Path, some: list[tuple[str, str]]) -> list[Row]:
    d = OUT / "engine"
    d.mkdir()
    rows = []

    def check(path: Path, model: str) -> list[list[str]]:
        r = subprocess.run([binary, "engine", path, model], capture_output=True, text=True, timeout=1800)
        if r.returncode:
            raise SystemExit(f"{path} {model}: {r.stderr[:600]}")
        return [x.split("\t") for x in r.stdout.splitlines()]

    text, count = source(some)
    (d / "vectors.spock").write_text(text)
    for backend, kind, what in check(d / "vectors.spock", "vectors"):
        rows.append((f"engine: {backend}", "ok" if kind == "ok" else "FAILED", f"{count} answers, {kind} {what}"))
    # One wrong bit, in one sum.
    parts = re.findall(r"fn (part\d+)\(\) -> Bool \{\n(.*?)\n\}\n", text, re.S)
    target = next((n, b) for n, b in parts if re.search(r"add32\(", b))
    call = re.search(r"(add32\(\d+u32, \d+u32, )(\d+)(u32\))", target[1])
    wrong = target[1].replace(call.group(0), f"{call.group(1)}{int(call.group(2)) ^ 1}{call.group(3)}", 1)
    (d / "wrong.spock").write_text(text.replace(target[1], wrong, 1))
    for backend, kind, what in check(d / "wrong.spock", "vectors"):
        good = kind == "assumption" and what.endswith(target[0])
        rows.append((f"engine refuses a changed bit: {backend}", "ok" if good else "FAILED", f"{kind} {what}"))

    text, wanted = faults(some)
    (d / "faults.spock").write_text(text)
    for name, want in wanted:
        for backend, kind, what in check(d / "faults.spock", name):
            rows.append((f"engine: {name}, {backend}", "ok" if kind == "error" and want in what else "FAILED", f"{kind} {what}"))
    for name in ("equality", "ordered"):
        for backend, kind, what in check(HERE / f"{name}.spock", name):
            rows.append((f"engine: {name}, {backend}", "ok" if kind == "ok" else "FAILED", f"{kind} {what}"))

    # The example of the repository. Lean's run is the trace of the engine.
    ours: dict[str, list[list[str]]] = {"both": [], "unclamped": []}
    for x in run_lean("drift"):
        action, *state = x.split()
        ours[action].append(state)
    for model, action, want in (("exact_rational_sum", "", "ok"), ("f32_accumulation_drift", "both", "invariant"),
                                ("f16_overflow_nan", "unclamped", "invariant")):
        seen = check(DRIFT, model)
        for backend in ("machine", "vm"):
            kind = next(x[1] for x in seen if x[0] == backend and x[1] != "state")
            states = [x[2:] for x in seen if x[0] == backend and x[1] == "state"]
            trace = [[s[3], s[1].removeprefix("32:"), s[2].removeprefix("16:")] for s in states]
            good = kind == want and trace == (ours[action] if action else [])
            last = f"step {trace[-1][0]}, f32 {trace[-1][1]}, f16 {trace[-1][2]}" if trace else ""
            rows.append((f"{model}: {backend}", "ok" if good else "FAILED", f"{kind} {last}"))
    return rows


# Texts as a tool may find them, with what the reader says. The first are from `spock_report`.
JSON = [
    ("32", "-0.0", "not a pair"), ("32", "1.0", "not a pair"), ("32", "1.0000001192092896", "not a pair"),
    ("16", '"NaN"', "not a pair"), ("16", '"Infinity"', "not a pair"), ("16", '"-Infinity"', "not a pair"),
    ("32", "[32,1065353217]", "3f800001"), ("16", "[16,31744]", "7c00"), ("16", "[16,32256]", "7e00"),
    ("32", "[32,2147483648]", "80000000"), ("32", "[32,0]", "0"),
    ("64", "[64,9223372036854775808]", "8000000000000000"), ("64", "[64,18442240474082181120]", "fff0000000000000"),
    ("64", "[64,9218868437227405313]", "noncanonical NaN"), ("64", "[64,9007199254740993]", "20000000000001"),
    ("16", "[16,65024]", "noncanonical NaN"), ("32", "[32,2143289345]", "noncanonical NaN"),
    ("32", "[64,4607182418800017408]", "width"), ("64", "[32,1065353217]", "width"), ("16", "[8,56]", "width"),
    ("16", "[16,65536]", "range"), ("32", "[32,-1]", "not two whole numbers"),
    ("32", "[32,1.5]", "not two whole numbers"), ("32", '["32",0]', "not two whole numbers"),
    ("32", "[32]", "not a pair"), ("32", "[32,0,0]", "not a pair"), ("32", '{"width":32,"bits":0}', "not a pair"),
    ("32", "null", "not a pair"),
    ("8", "[8,56]", "38"), ("8", "[8,128]", "80"), ("8", "[8,254]", "fe"), ("8", "[8,127]", "7f"),
    ("8", "[8,255]", "noncanonical NaN"), ("8", "[8,256]", "range"), ("8", "[16,56]", "width"),
]


def wire() -> list[Row]:
    ask, got = OUT / "wire.txt", OUT / "wire.lean.txt"
    ask.write_text("".join(f"json\t{w}\t{text}\n" for w, text, _ in JSON))
    run_lean(str(ask), str(got))
    answers = got.read_text().splitlines()
    return [(f"wire: f{w} {text}", "ok" if a == want else "FAILED", a) for (w, text, want), a in zip(JSON, answers, strict=True)]


def report(rows: list[Row]) -> None:
    (OUT / "results.tsv").write_text("".join("\t".join(row) + "\n" for row in rows))
    failed = [row for row in rows if row[1] != "ok"]
    for row in rows:
        if row[1] != "ok" or not row[0].startswith(("audit: ", "wire: ")):
            print("\t".join(row))
    print(f"{len(rows) - len(failed)} of {len(rows)} ok")
    if failed:
        raise SystemExit(1)


def main() -> None:
    global BUILD, OUT, LEAN
    match sys.argv[1:]:
        case ["owned", base]:
            place = LANE.relative_to(ROOT)
            files = [str(place / f"{m}.lean") for m in MODULES]
            owned(base, [*files, str(place / "TASKS_FLOAT.md"), str(HERE.relative_to(ROOT))])
        case [("controls" | "parity") as what, build, out, lean_]:
            BUILD, OUT, LEAN = Path(build).resolve(), Path(out).resolve(), Path(lean_).resolve()
            OUT.mkdir(parents=True)
            if what == "controls":
                rows = audits()
                with ThreadPoolExecutor(limited(6)) as pool:
                    rows += pool.map(mutant, MUTANTS)
            else:
                binary = rust()
                rows, some = compare(binary)
                rows += engine(binary, some) + wire()
            report(rows)
        case _:
            raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
