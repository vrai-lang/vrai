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

LEANFLAGS = ["-j1", "-M6000", "-s262144"]
PROOFS = ["V11Float", "V11FloatRound", "V11FloatWider", "V11FloatLiteral", "V11FloatCodec", "V11FloatVectors"]
MODULES = [*PROOFS, "V11FloatWire"]
# What each module may import. The JSON reader is in none of them.
IMPORTS = {
    "V11Float": ["V11Value"], "V11FloatRound": ["V11Float"], "V11FloatWider": ["V11FloatRound"],
    "V11FloatLiteral": ["V11FloatWider"], "V11FloatCodec": ["V11FloatWider"],
    "V11FloatVectors": ["V11FloatLiteral", "V11FloatCodec", "V11Core"],
    "V11FloatWire": ["V11FloatCodec", "Lean.Data.Json"],
}
BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|partial|opaque|extern|implemented_by"
                    r"|Float32|Float|csimp|reduceBool|trustCompiler|maxRecDepth|set_option)\b")
# The interface for 13C. None of these reaches a machine float or compiled evaluation.
INTERFACE = ["eval", "literal", "encode", "decode", "toV", "ofV", "key", "whole", "convert", "ofBits", "isZero",
             "canonical", "add", "sub", "mul", "neg", "cmp"]
Row = tuple[str, str, str]

# Name, module, text, replacement. Each must stop some module of PROOFS from compiling.
MUTANTS = [
    ("ties go to the odd significand", "V11Float", "Nat.beq (s % 2) 0) then s", "Nat.beq (s % 2) 1) then s"),
    ("ties go away from zero", "V11Float", "(!Nat.beq r d || Nat.beq (s % 2) 0)", "!Nat.beq r d"),
    ("ties go toward zero", "V11Float", "Nat.ble r d && (!Nat.beq r d || Nat.beq (s % 2) 0)", "Nat.ble r d"),
    ("rounding truncates", "V11Float", "(s % 2) 0) then s else s + 1", "(s % 2) 0) then s else s"),
    ("a large result does not overflow", "V11Float", "(Nat.min (e * 2 ^ w.frac + s) w.inf)", "(e * 2 ^ w.frac + s)"),
    ("overflow gives the largest number", "V11Float", "+ s) w.inf)", "+ s) (w.inf - 1))"),
    ("the subnormals have one exponent less", "V11Float", "| .f32 => 149", "| .f32 => 150"),
    ("another NaN is canonical", "V11Float", "w.inf + 2 ^ (w.frac - 1)", "w.inf + 1"),
    ("a zero loses its sign", "V11Float", "| .ofNat 0 => signed w neg 0", "| .ofNat 0 => signed w false 0"),
    ("a sum that cancels is negative", "V11Float", "ofUnits w (a && b)", "ofUnits w (a || b)"),
    ("infinity less infinity is infinity", "V11Float", "if a == b then signed w a w.inf else w.nan", "signed w a w.inf"),
    ("zero times infinity is infinity", "V11Float", "if Nat.beq s 0 then w.nan else signed", "if Nat.beq s 0 then w.inf else signed"),
    ("a product has the sign of its first factor", "V11Float", "round w (a != b)", "round w a"),
    ("a difference is a sum", "V11Float", "(unpack w a).add w (unpack w b).neg", "(unpack w a).add w (unpack w b)"),
    ("NaN equals NaN", "V11Float", "| .nan, _ | _, .nan => none", "| .nan, .nan => some .eq | .nan, _ | _, .nan => none"),
    ("NaN is less than anything", "V11Float", "| .nan, _ | _, .nan => none", "| .nan, _ | _, .nan => some .lt"),
    ("the infinities are swapped", "V11Float", "some (bcmp b a)", "some (bcmp a b)"),
    ("<= is <", "V11Float", "| some .lt | some .eq => true", "| some .lt => true"),
    ("division is multiplication", "V11Float", "  | .neg, [a] => .float", "  | .div, [a, b] => .float (mul w a b)\n  | .neg, [a] => .float"),
    ("a literal is f32 by default", "V11FloatLiteral", "want.getD .f64", "want.getD .f32"),
    ("the expected type beats the suffix", "V11FloatLiteral", "| .of w => .ok (w, d.float w)",
     "| .of v => let w := want.getD v; .ok (w, d.float w)"),
    ("f8 is read as f16", "V11FloatLiteral", "| .f8 => .error .f8", "| .f8 => .ok (.f16, d.float .f16)"),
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

AUDIT = """import V11FloatVectors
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

FRAC, EXPO = {16: 10, 32: 23, 64: 52}, {16: 5, 32: 8, 64: 11}
BINARY = ["add", "sub", "mul"]
COMPARE = ["eq", "ne", "lt", "le", "gt", "ge", "order"]
UNARY = ["neg", "isNaN", "isInfinite", "isFinite", "isZero", "bits"]


def limits(w: int) -> tuple[int, int, int]:
    """The sign bit, the infinity and the canonical NaN."""
    inf = ((1 << EXPO[w]) - 1) << FRAC[w]
    return 1 << (w - 1), inf, inf | 1 << (FRAC[w] - 1)


def exact(w: int, bits: int) -> Fraction:
    """The magnitude of finite bits, by the standard and not by the Lean text."""
    e, f = (bits >> FRAC[w]) % (1 << EXPO[w]), bits % (1 << FRAC[w])
    bias = (1 << (EXPO[w] - 1)) - 1
    return Fraction(f if e == 0 else f + (1 << FRAC[w])) * Fraction(2) ** (max(e, 1) - bias - FRAC[w])


def edges(w: int) -> list[int]:
    sign, inf, nan = limits(w)
    p, one = 1 << FRAC[w], ((1 << (EXPO[w] - 1)) - 1) << FRAC[w]
    half_ulp = one - (FRAC[w] + 1) * p
    top_half = inf - (FRAC[w] + 2) * p
    small = [0, 1, 2, 3, p // 2, p - 1, p, p + 1, 2 * p - 1, 2 * p, half_ulp - 1, half_ulp, half_ulp + 1,
             one - p, one - 1, one, one + 1, one + 2, one + p // 2, one + p - 1, one + p,
             top_half - 1, top_half, inf - p, inf - 2, inf - 1, inf]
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
    return [f"lit\t{rng.choice(('-', '16', '32', '64'))}\t{x}f{w}" if rng.random() < 0.5 else f"lit\t{w}\t{x}" for x in out]


def garbage(rng: random.Random, n: int) -> list[str]:
    """Texts over the characters of a literal, most of which are none."""
    return ["lit\t-\t" + "".join(rng.choice("0123.e+-_f1632648") for _ in range(rng.randint(1, 8))) for _ in range(n)]


def requests() -> dict[str, list[str]]:
    rng = random.Random(754)
    groups: dict[str, list[str]] = {}
    for w in (16, 32, 64):
        e = edges(w)
        two = [(a, b) for a in e for b in e]
        groups[f"f{w} edges"] = [f"{op}\t{w}\t{a:x}\t{b:x}" for a, b in two for op in BINARY + COMPARE]
        groups[f"f{w} pairs"] = [f"{op}\t{w}\t{a:x}\t{b:x}" for a, b in pairs(rng, w, 60000) for op in BINARY]
        groups[f"f{w} comparisons"] = [f"{op}\t{w}\t{a:x}\t{b:x}" for a, b in pairs(rng, w, 10000) for op in COMPARE]
        raw = range(1 << 16) if w == 16 else [*e, *(rng.randrange(1 << w) for _ in range(20000)),
                                              *(limits(w)[1] + rng.randrange(1 << FRAC[w]) for _ in range(2000))]
        groups[f"f{w} one argument"] = [f"{op}\t{w}\t{a:x}" for a in raw for op in UNARY + ["to16", "to32", "to64"]]
        groups[f"f{w} literals"] = numbers(rng, w, 6000)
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
        e = x.numerator.bit_length() - x.denominator.bit_length()
        e -= Fraction(2) ** e > x
        middles.append((e + 1023 << 52) + int((x / Fraction(2) ** e - 1) * (1 << 52)))
    groups["f64 to f16, every tie"] = [f"to16\t64\t{s | m + d:x}" for m in middles for d in (-1, 0, 1) for s in (0, 1 << 63)]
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
        subprocess.run(["cargo", "build", "--release", "--target-dir", target], cwd=d, check=True, stdout=log, stderr=log)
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

        with ThreadPoolExecutor(8) as pool:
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
        some += [(q, a) for q, a, _ in rng.sample(answers, 150)]
    rows.append(("requests", "ok", f"{total} compared"))
    return rows, some


def source(some: list[tuple[str, str]]) -> tuple[str, int]:
    """A model whose assumptions are the given answers. Each value passes through a parameter."""
    text, calls = "", []
    signs = {"add": "+", "sub": "-", "mul": "*", "eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
    methods = {"isNaN": "is_nan", "isInfinite": "is_infinite", "isFinite": "is_finite"}
    casts = {"to16": 16, "to32": 32, "to64": 64}
    for w in (16, 32, 64):
        for op, sign in signs.items():
            x = f"f{w}::from_bits(a) {sign} f{w}::from_bits(b)"
            body, ty = (f"({x}).to_bits() == c", f"u{w}") if op in BINARY else (f"({x}) == c", "Bool")
            text += f"fn {op}{w}(a: u{w}, b: u{w}, c: {ty}) -> Bool {{ {body} }}\n"
        for op, method in methods.items():
            text += f"fn {op.lower()}{w}(a: u{w}, c: Bool) -> Bool {{ f{w}::from_bits(a).{method}() == c }}\n"
        text += f"fn neg{w}(a: u{w}, c: u{w}) -> Bool {{ (-f{w}::from_bits(a)).to_bits() == c }}\n"
        text += f"fn bits{w}(a: u{w}, c: u{w}) -> Bool {{ f{w}::from_bits(a).to_bits() == c }}\n"
        for op, v in casts.items():
            text += f"fn {op}_{w}(a: u{w}, c: u{v}) -> Bool {{ f{w}::from_bits(a).to_f{v}().to_bits() == c }}\n"
    for q, a in some:
        op, w, *args = q.split("\t")
        if op in ("isZero", "order") or a == "error":
            continue
        if op == "lit":
            v, bits = a.split()
            if re.search(r"f\d+$", args[0]):
                calls.append(f"({args[0]}).to_bits() == {int(bits, 16)}u{v}")
            continue
        given = [f"{int(x, 16)}u{w}" for x in args]
        result = a if a in ("true", "false") else f"{int(a, 16)}u{casts.get(op, w)}"
        name = f"{op}_{w}" if op in casts else f"{op.lower()}{w}"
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

    for backend, kind, what in check(HERE / "equality.spock", "equality"):
        rows.append((f"engine: equality, {backend}", "ok" if kind == "ok" else "FAILED", f"{kind} {what}"))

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
                with ThreadPoolExecutor(6) as pool:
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
