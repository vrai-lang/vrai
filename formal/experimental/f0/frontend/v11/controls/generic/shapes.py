"""Patterns of every shape, read by Rust and by Lean.

run.py runs these if it has the Rust engine. The programs are generated, and the engine gives the verdict of each. Each
takes one value apart in one place. The number of its states tells which arm was taken and what every name of the
pattern stands for afterwards, since a local of that name was there before. Many of the names are constructors: of the
type, of another one, of two types.

- If both give a verdict, it is the same.
- What Rust refuses, Lean refuses.
- Lean may refuse what Rust takes. STRICTER counts these by reason, so that no refusal is new unseen.
"""
import json
import os
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
from typing import Callable, NamedTuple

sys.path.append(str(Path(__file__).resolve().parents[3]))
from worker_limit import limited  # noqa: E402

TYPES = """type E = | A | B;
type EE = E;
type U = | Un;
type L = | lo | hi;
type T1 = | tw | t2;
type T2 = | tw | t3;
type S1 = | un;
type S2 = | un;
type C = | Pos(E, L) | Nam { A: E, lo: L };
struct O { k: Int }
struct Z { a: Int }
struct W { A: E }
struct X { Un: U, lo: L }
struct Y { tw: Z, v: E }
struct R { tw: T1 }
struct N { None: Option<E> }
struct G { Some: Option<E> }
struct Q { w: W, c: C }
const Kn: Int = 1;
const kn: Int = 1;
const W: U = Un;
impl O { fn v(self) -> Int { 1 } }
impl E { fn v(self) -> Int { match self { E::A => 2, E::B => 3 } } }
impl U { fn v(self) -> Int { 4 } }
impl L { fn v(self) -> Int { match self { L::lo => 5, L::hi => 6 } } }
impl T1 { fn v(self) -> Int { match self { T1::tw => 7, T1::t2 => 8 } } }
impl S1 { fn v(self) -> Int { 10 } }
impl Z { fn v(self) -> Int { 9 } }
"""
# The names that a pattern may bind and that have a local before it. No body reads another one. `W` is also a type and
# a constant, and no pattern here binds it: it stays the local.
NAMES = ["A", "B", "Un", "lo", "tw", "un", "v", "w", "W"]
WEIGHTS = [1, 3, 5, 7]
LEAF = ["_", "v", "A", "Un", "lo", "tw", "None", "Free", "kn", "Kn"]

# Each type with its values and the patterns that are tried on them.
SHAPES: dict[str, tuple[list[str], list[str]]] = {
    "E": (["A", "B"], [*LEAF, "B", "E::A", "EE::A", "U::Un", "A | B", "A | v", "v | w", "A {}", "A()", "(A)"]),
    "U": (["Un"], [*LEAF, "U::Un", "Un | Un", "E::A"]),
    "L": (["lo", "hi"], [*LEAF, "hi", "L::lo", "lo | hi"]),
    "T1": (["T1::tw", "t2"], [*LEAF, "t2", "t3", "T1::tw", "T2::tw", "tw | t2"]),
    "Int": (["1", "2"], [*LEAF, "1", "1 | 2", "true"]),
    "Bool": (["true", "false"], [*LEAF, "true", "true | false", "1"]),
    "Z": (["Z { a: 1 }"], [*LEAF, "Z { .. }", "Z { a: _ }", "Z { a: 1 }", "Z { a: 2 }", "Z {}", "W { .. }"]),
    "Option<E>": (["None", "Some(A)", "Some(B)"],
                  [*LEAF, "Some(_)", "Some(v)", "Some(A)", "Some(lo)", "Some(E::B)", "Some(A) | None", "Some(A | B)",
                   "Some(v) | None", "Some(v) | Some(v)", "Option::None", "Option::Some(v)", "Some", "Some()"]),
    "Option<L>": (["None", "Some(lo)", "Some(hi)"], ["Some(lo)", "Some(v)", "Some(tw)", "lo"]),
    "Option<Option<E>>": (["None", "Some(None)", "Some(Some(B))"],
                          ["Some(None)", "Some(Some(A))", "Some(Some(v))", "Some(v)", "None | Some(None)"]),
    "Result<E, L>": (["Ok(A)", "Ok(B)", "Err(lo)", "Err(hi)"],
                     [*LEAF, "Ok(_)", "Ok(v)", "Ok(A)", "Ok(lo)", "Err(v)", "Err(lo)", "Err(A)", "Ok(A) | Err(lo)",
                      "Ok(v) | Err(v)", "Ok(v) | Err(_)", "Result::Ok(v)", "Ok", "Some(v)"]),
    "W": (["W { A: A }", "W { A: B }"],
          [*LEAF, "W { A }", "W { .. }", "W { A, .. }", "W { A: A }", "W { A: B }", "W { A: v }", "W { A: Un }",
           "W { A: E::A }", "W { A } | W { A: B }", "W { A: A | B }", "W { A, A }", "W { A: A, A: v }", "W { B }",
           "W {}"]),
    "X": (["X { Un: Un, lo: lo }", "X { Un: Un, lo: hi }"],
          ["X { Un, lo }", "X { Un, .. }", "X { lo, .. }", "X { lo, Un }", "X { Un: v, lo }", "X { Un, lo: v }",
           "X { Un: lo, lo: Un }", "X { Un: v, lo: v }", "X { Un: v, lo: w }", "X { Un }"]),
    "Y": (["Y { tw: Z { a: 1 }, v: A }", "Y { tw: Z { a: 1 }, v: B }"],
          ["Y { tw, v }", "Y { tw, .. }", "Y { v, .. }", "Y { v, tw }", "Y { tw, v: A }", "Y { tw, v: tw }",
           "Y { tw: v, v: tw }", "Y { tw: Z { a: 1 }, v }"]),
    "R": (["R { tw: T1::tw }", "R { tw: t2 }"], ["R { tw }", "R { tw: T1::tw }", "R { tw: v }", "R { tw: T2::tw }"]),
    "N": (["N { None: None }", "N { None: Some(B) }"],
          ["N { None }", "N { None: None }", "N { None: Some(v) }", "N { None: Some(A) }", "N { None: _ }"]),
    "G": (["G { Some: None }", "G { Some: Some(B) }"], ["G { Some }", "G { Some: Some(v) }", "G { Some: None }"]),
    "C": (["Pos(A, lo)", "Pos(B, hi)", "Nam { A: A, lo: lo }", "Nam { A: B, lo: lo }", "Nam { A: B, lo: hi }"],
          [*LEAF, "Pos(A, lo)", "Pos(v, w)", "Pos(v, lo)", "Pos(v, v)", "Pos(A)", "Pos(..)", "Pos", "C::Pos(A, v)",
           "Pos {}",
           "Nam { A, lo }", "Nam { lo, A }", "Nam { A, .. }", "Nam { lo, .. }", "Nam { A: v, lo }", "Nam { A, lo: v }",
           "Nam { A: B, lo }", "C::Nam { A, lo: v }", "Nam { .. }", "Nam { A }", "Nam(A, lo)", "Nam",
           "Pos(v, _) | Nam { A: v, .. }", "Pos(A, _) | Nam { A, .. }", "Pos(v, lo) | Nam { lo, A: v }"]),
    "Q": (["Q { w: W { A: A }, c: Pos(B, lo) }", "Q { w: W { A: B }, c: Nam { A: A, lo: hi } }"],
          ["Q { w: W { A }, .. }", "Q { w: W { A }, c: Nam { A, .. } }", "Q { w: W { A: v }, c: Nam { A, lo: w } }",
           "Q { c: Pos(v, lo), w: W { A } }", "Q { c: Nam { lo, .. }, .. }", "Q { w: W { A: v }, c: _ }"]),
    "Option<W>": (["None", "Some(W { A: A })", "Some(W { A: B })"],
                  ["Some(W { A })", "Some(W { A: v })", "Some(W { A: B })", "None | Some(W { A })"]),
    "(E, L)": (["(A, lo)", "(B, lo)", "(B, hi)"],
               [*(f"({p}, {q})" for p, q in product(["v", "A", "lo", "Un"], ["w", "v", "lo", "A", "_"])), "(v, w, _)",
                "(v)", "(A, v) | (B, v)", "(A, v) | (v, A)", "(A | B, lo | hi)", "(E::A, L::lo)"]),
    "(E, E)": (["(A, A)", "(A, B)", "(B, A)"],
               ["(v, w)", "(v, v)", "(A, A)", "(A, v) | (v, A)", "(v, w) | (w, v)", "(A, v) | (B, v)", "(A | B, v)",
                "((A, v) | (B, v))"]),
    "(U, L)": (["(Un, lo)", "(Un, hi)"],
               ["(Un, v)", "(Un, Un)", "(v, Un)", "(Un, lo)", "(U::Un, v)", "(_, Un)", "(Un, _)", "(Un | Un, v)"]),
    "(Z, U)": (["(Z { a: 1 }, Un)"], ["(Un, Un)", "(Un, v)", "(v, Un)", "(Un, U::Un)", "(Z { .. }, Un)"]),
    # A name that binds first and is an only constructor after that. Two types have it, so it is a name for `Z`.
    "(Z, S1)": (["(Z { a: 1 }, S1::un)"], ["(un, un)", "(un, v)", "(v, un)", "(un, S1::un)"]),
    "(X, Z)": (["(X { Un: Un, lo: hi }, Z { a: 1 })"],
               ["(X { Un, lo: _ }, v)", "(X { Un, lo: _ }, Un)", "(X { Un: Un, lo: v }, Un)", "(X { lo, .. }, Un)"]),
    "Option<(U, L)>": (["None", "Some((Un, lo))"], ["Some((Un, v))", "Some((v, Un))", "Some((Un, lo))"]),
    "(Z, T1)": (["(Z { a: 1 }, T1::tw)", "(Z { a: 1 }, t2)"],
                ["(tw, tw)", "(tw, v)", "(v, tw)", "(lo, lo)", "(A, _)", "(Z { a: _ }, tw)", "(tw, T1::tw)",
                 "(tw, T2::tw)"]),
    "((E, Z), W)": (["((A, Z { a: 1 }), W { A: B })", "((B, Z { a: 1 }), W { A: A })"],
                    ["((A, _), W { A })", "((v, w), W { A })", "((v, A), W { A: w })", "((v, w), _)", "((v, w), v)",
                     "((_, A), W { A })", "((A, lo), W { A: A })"]),
}


def nested(s: str, rest: str) -> str:
    return "(" * 40 + s + f", {rest})" * 40


# As deep as no reader once went.
SHAPES[nested("W", "Int")] = ([nested("W { A: B }", "0")],
                              [nested(p, "_") for p in ("v", "W { A }", "W { A: v }", "W { A: B }", "lo", "tw")])


class Shape(NamedTuple):
    place: str
    type: str
    value: str
    pattern: str


def body(pattern: str) -> str:
    """What the names stand for, as one number of at least 1."""
    seen = [x for x in NAMES if re.search(rf"\b{x}\b", pattern)]
    return " + ".join(["1", *(f"{k} * {x}.v()" for k, x in zip(WEIGHTS, seen))])


def source(s: Shape) -> str:
    out = body(s.pattern)
    # What stands there with a type that has no `v`. An `Int` has none, and nor has an `Option`.
    if s.type in ("Int", "Bool", "Option<E>", "Option<L>", "Result<E, L>", "C", "W") and s.pattern in NAMES:
        out = "1"
    begin = f"let x: {s.type} = {s.value}; " + " ".join(f"let {x} = O {{ k: 0 }};" for x in NAMES)
    guard, value = "", {
        "arm": f"match x {{ {s.pattern} => {out}, _ => 0 }}",
        "last arm": f"match x {{ {s.pattern} => {out} }}",
        "guarded arm": f"match x {{ {s.pattern} if {out} > 4 => {out}, _ => 0 }}",
        "let": f"let {s.pattern} = x; {out}",
        "binder": f"choose k in 0..99 {{ exists {s.pattern} in {{x}} {{ k == {out} }} }}",
        "arm in a closure":
            f"[x].fold(0, fn(t: Int, y: {s.type}) -> Int {{ match y {{ {s.pattern} => {out}, _ => 0 }} }})",
        "let in a closure": f"[x].fold(0, fn(t: Int, y: {s.type}) -> Int {{ let {s.pattern} = y; {out} }})",
        "closure": f"[x].fold(0, fn(t: Int, {s.pattern}: {s.type}) -> Int {{ {out} }})",
        "callback": f"match Some(x).map(fn({s.pattern}) {{ {out} }}) {{ Some(k) => k, None => 0 }}",
        "require let": "0",
    }[s.place]
    if s.place == "require let":
        guard = f"{begin} require let {s.pattern} = x; require self.n < {out};"
    else:
        guard = "require self.n < self.value();"
    return f"""{TYPES}struct S {{ n: Int }}
impl S {{
    action init() -> S {{ S {{ n: 0 }} }}
    action next(self) -> S {{ {guard} S {{ n: self.n + 1 }} }}
    fn value(self) -> Int {{ {begin} {value} }}
    fn ok(self) -> Bool {{ self.n >= 0 }}
}}
model m {{ init = S::init; next = S::next; deadlock = false; invariants = [S::ok]; }}
"""


# Where a pattern may fail to match it is tried on every value. Where it may not, on the last one.
PARTIAL = ["arm", "arm in a closure", "require let"]
TOTAL = ["last arm", "let", "let in a closure", "binder", "closure", "callback"]
SHAPE = [Shape(place, t, v, p) for t, (values, patterns) in SHAPES.items() for p in patterns
         for place, some in [*((x, values) for x in PARTIAL), ("guarded arm", values[-1:]),
                             *((x, values[-1:]) for x in TOTAL)] for v in some]

# What Lean refuses and Rust takes, by the reason that Lean gives.
STRICTER = {
    "refused value: a closure binds a name twice": 17,
    "refused value: pattern: alternatives bind different names": 3,
    "refused value: pattern: constructor of another type": 5,
    "refused value: pattern: constructor pattern": 4,
    "refused value: pattern: payload shape": 9,
    "refused value: pattern: repeated name": 34,
    "refused value: pattern: reserved name": 6,
    "refused value: pattern: unknown constructor": 75,
    "unread gap: alternatives bind different names": 5,
    "unread gap: constructor of another type": 12,
    "unread gap: constructor pattern": 8,
    "unread gap: payload shape": 21,
    "unread gap: repeated name": 76,
    "unread gap: reserved name": 2,
    "unread gap: unknown constructor": 139,
}

RUN = """import V11SpecializeSearch
def main (args : List String) : IO Unit := do
  let [list] := args | throw (.userError "usage: list")
  for graph in (← IO.FS.lines list) do
    IO.println s!"graph\\t{graph}"
    try discard <| F0.V11.Search.mainG [graph, "m", "700", graph ++ ".cert"]
    catch e => IO.println s!"refused\\t{e}"
"""


def verdicts(d: Path, graphs: list[Path], lean: Path, library: Path) -> dict[str, str]:
    """The last line of the search for each graph."""
    listed = d / f"{graphs[0].stem}.list"
    listed.write_text("".join(f"{g}\n" for g in graphs))
    r = subprocess.run([lean, "-j1", "--run", d / "Shapes.lean", listed], capture_output=True, text=True, timeout=1800,
                       env=dict(os.environ, LEAN_PATH=str(library)))
    if r.returncode:
        raise SystemExit(f"shapes: {r.stdout[-300:]}{r.stderr[-600:]}")
    said = [part.splitlines() for part in r.stdout.split("graph\t")[1:]]
    return {Path(lines[0]).stem: lines[-1].replace("\t", " ") for lines in said}


def compare(out: Path, lean: Path, library: Path, dump: Callable[[Path, str, Path], bool],
            engine: Callable[[Path, str, str], str]) -> list[tuple[str, str, str]]:
    out.mkdir()
    (out / "Shapes.lean").write_text(RUN)

    def rust(i: int) -> tuple[bool, str]:
        (out / f"s{i}.spock").write_text(source(SHAPE[i]))
        return dump(out, f"s{i}.spock", out / f"s{i}.json"), engine(out, f"s{i}.spock", "m")

    with ThreadPoolExecutor(limited(6)) as pool:
        says = list(pool.map(rust, range(len(SHAPE))))
        read = [out / f"s{i}.json" for i, (parsed, _) in enumerate(says) if parsed]
        parts = [read[k::6] for k in range(6)]
        found = {k: v for part in pool.map(lambda gs: verdicts(out, gs, lean, library), parts) for k, v in part.items()}
    rows, stricter, both = [], Counter(), Counter()
    for i, (parsed, rust_says) in enumerate(says):
        lean_says = found[f"s{i}"] if parsed else "unread by the parser"
        kind = lean_says.split()[0]
        why = re.sub(r" at \d+.*| at \S+$", "", lean_says)
        name = "shape: {} {}: {} = {}".format(*(SHAPE[i][k] for k in (0, 1, 3, 2)))
        if kind in ("refused", "unread"):
            if rust_says != "refused":
                stricter[why] += 1
            else:
                both["refused"] += 1
        elif " ".join(lean_says.split()[:2]) == rust_says and kind == "safe":
            both["the same verdict"] += 1
        else:
            rows.append((name, "FAILED", f"Lean {lean_says}, Rust {rust_says}"))
    rows += [(f"shapes that only Rust reads: {why}", "ok" if stricter[why] == STRICTER.get(why, 0) else "FAILED",
              str(stricter[why])) for why in sorted(stricter.keys() | STRICTER.keys())]
    return rows + [(f"shapes: {k}", "ok" if n else "FAILED", str(n)) for k, n in sorted(both.items())]
