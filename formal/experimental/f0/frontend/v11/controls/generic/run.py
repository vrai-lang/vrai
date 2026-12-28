"""Controls of generic functions and closures: every rule, broken in turn.

    python3 -B run.py BUILD OUT LEAN DUMP [SPOCK]

BUILD is a build of this lane (`just build`), and OUT must not exist yet. The run

- searches the models of closures.spock and of generic_pipeline.spock, and compares the result with MODELS. With
  SPOCK it compares the Rust engine as well. That is observed evidence and never a verdict. The engine has to be
  built with the feature spock_types/experimental-upstream, or it refuses generic functions;
- reads every graph of the pinned corpus. All but one have nothing to do, and have to come back as they are;
- compiles V11SpecializeControls and V11SpecializeTargets beside freshly exported graphs, and audits every theorem;
- changes one place in a source, and proves that the changed model has no verdict, or the verdict it has then, and
  that the old first-order form is not that of the changed source;
- does the same for the small programs of PROGRAMS, which ask for one rule each. The limits are among them;
- with SPOCK, reads every pattern of shapes.py with Rust and with Lean, and compares the two;
- checks that the meaning of a verdict rests on no certificate, and that this check notices one.
"""
import csv
import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANE = HERE.parent.parent
sys.path.insert(0, str(LANE))
from prove import HEADER, ROOT, export as corpus  # noqa: E402
sys.path.append(str(HERE.parents[2]))
from worker_limit import limited  # noqa: E402
sys.path.append(str(HERE))
import shapes  # noqa: E402

EXAMPLES = ROOT / "spock/examples"
BUILD, OUT, LEAN, DUMP = (Path(x).resolve() for x in sys.argv[1:5])
SPOCK = Path(sys.argv[5]).resolve() if len(sys.argv) > 5 else None
Row = tuple[str, str, str]

# What the search says of each model: the number of states or the failure, and what the claim leaves out.
MODELS: dict[tuple[str, str], str] = {
    ("generic_pipeline", "calibrated_batch"): "safe 22 -",
    ("generic_pipeline", "unclipped_gain"): 'violation 4 ["false",0] expect@4',
    ("closures", "captures"): "safe 3 -", ("closures", "kinds"): "safe 3 -", ("closures", "shadows"): "safe 3 -",
    ("closures", "order"): "safe 3 -", ("closures", "stops"): "safe 3 -", ("closures", "nested"): "safe 3 -",
    ("closures", "inferred"): "safe 3 -", ("closures", "faults"): 'violation 1 ["fault",0] -',
    ("closures", "bounded"): "safe 2 properties@5",
}

# The only file of the pinned corpus with something to do. The closures of the others are in temporal formulas.
MIXED = {"spock/examples/generic_pipeline.spock"}

RAW = "map_seq(self.readings, fn(v) { v * g })"
CLAMPED = "map_seq(self.readings, fn(v) { clamp_reading(v * g, 10) })"
FALSE, FAULT = 'violation ["false",0] -', 'violation ["fault",0] -'
FORMULA_REFUSED = "refused grows: a generic call outside a typed state predicate"


LOW = 'violation ["false",0] expect@4'


def formula(text: str) -> list[tuple[str, str]]:
    """Give closures.spock's formula another body, and list it in `captures`."""
    return [("eventually(fn(s: State) { s.out.all(fn(v: Int) { v > 1 }) })", text),
            ("invariants = [State::captures]; }", "invariants = [State::captures]; properties = [State::grows]; }")]


# Name, source, model, text to replace and its replacement. Then the result of the search, and the engine's if it
# is not the same.
SOURCES = [
    # the targets
    ("the clamp is gone", "generic_pipeline", "calibrated_batch", [(CLAMPED, RAW.replace("v * g", "v * g + 0"))],
     FALSE, None),
    ("the clamp is on the capture", "generic_pipeline", "calibrated_batch",
     [("clamp_reading(v * g, 10)", "v * clamp_reading(g, 10)")], FALSE, None),
    ("the callbacks of the two actions are swapped", "generic_pipeline", "unclipped_gain",
     [(CLAMPED, "SWAP"), (RAW, CLAMPED), ("SWAP", RAW)], "safe 22 expect@4", None),
    ("a closure captures 1 for the gain", "generic_pipeline", "unclipped_gain",
     [("let scaled = " + RAW, "let g = 1;\n        let scaled = " + RAW)], "safe 4 expect@4", None),
    ("the gain stays at 1", "generic_pipeline", "unclipped_gain", [("self.gain < 4", "self.gain < 1")],
     "safe 1 expect@4", None),
    ("the bound of the sum is one lower", "generic_pipeline", "calibrated_batch", [("<= 30", "<= 29")], FALSE, None),
    ("the bound of a reading is one lower", "generic_pipeline", "calibrated_batch", [("v <= 10", "v < 10")],
     FALSE, None),
    ("the bound of a reading is one higher", "generic_pipeline", "unclipped_gain", [("v <= 10", "v <= 11")],
     LOW, None),
    ("the fold starts at 1", "generic_pipeline", "calibrated_batch", [("fold(0,", "fold(1,")], FALSE, None),
    ("the types are written at the call", "generic_pipeline", "unclipped_gain",
     [(RAW, RAW.replace("map_seq", "map_seq::<Int, Int>"))], LOW, None),
    # captures and copies
    ("a closure captures the other local", "closures", "captures", [("fn(v) { v + h }", "fn(v) { v + g }")],
     FALSE, None),
    ("a closure hides what it captured", "closures", "captures",
     [("fn(v) { v + h }", "fn(v) { let h = 0; v + h }")], FALSE, None),
    ("a parameter has the name of a capture", "closures", "captures", [("fn(v) { v + h }", "fn(h) { h + h }")],
     FALSE, None),
    ("the later local is taken for the earlier", "closures", "shadows",
     [("let g = 1;\n        let first = map_seq([5, 6], fn(x) { x * g });\n        let g = 100;",
       "let g = 1;\n        let g = 100;\n        let first = map_seq([5, 6], fn(x) { x * g });")], FALSE, None),
    ("the parameter does not hide the local", "closures", "shadows",
     [("fn(v) { let g = v + 1; g }", "fn(x) { let g = v + 1; g }")], FALSE, None),
    ("a call takes the other copy", "closures", "kinds", [("map_seq::<Int, Int>([1, 2], double)",
                                                          "map_seq::<Int, Bool>([1, 2], double)")],
     "refused kinds: a callback of another type", None),
    ("an outer closure loses its parameter", "closures", "nested",
     [("fn(y) { x * y + g }", "fn(x) { x * x + g }")], FALSE, None),
    # order
    ("the parameters of a fold are swapped", "closures", "order", [("fn(acc, v)", "fn(v, acc)")], FALSE, None),
    ("the sequence of a fold is turned", "closures", "order", [("[1, 2, 3].fold", "[3, 2, 1].fold")], FALSE, None),
    ("all goes on after a false", "closures", "stops", [("[self.n, 9, 0]", "[self.n, 0, 9]")], FAULT, None),
    ("all ends at a true", "closures", "faults", [("[self.n, 0, 9]", "[0, self.n, 9]")], FAULT, None),
    ("a false comes before the fault", "closures", "faults", [("[self.n, 0, 9]", "[self.n, 9, 0]")], FALSE, None),
    # A formula has a generic call only inside a typed state predicate.
    ("a generic call inside a state predicate of a formula", "closures", "captures",
     formula("eventually(fn(s: State) { unused(s.n) > 0 })"), "safe 3 properties@4", None),
    ("a generic call makes a formula", "closures", "captures", formula("always(unused(State::small))"),
     FORMULA_REFUSED, None),
    ("a generic call with type arguments makes a formula", "closures", "captures",
     formula("always(unused::<fn(State) -> Bool>(State::small))"), FORMULA_REFUSED, None),
    ("a closure is called in a formula", "closures", "captures",
     formula("eventually(fn(s: State) { unused(s.n) > 0 }) && (fn(x: Int) { x })(State::small)"),
     FORMULA_REFUSED, None),
    # arity
    ("a type argument is missing", "closures", "kinds", [("map_seq::<Int, Int>", "map_seq::<Int>")],
     "refused kinds: map_seq takes 2 type arguments, not 1", None),
    ("an argument is missing", "generic_pipeline", "unclipped_gain", [(RAW, "map_seq(self.readings)")],
     "refused calibrate_raw: map_seq takes 2 arguments, not 1", None),
    ("a closure has two parameters", "generic_pipeline", "unclipped_gain",
     [(RAW, "map_seq(self.readings, fn(v, w) { v * g })")],
     "refused calibrate_raw: expected a function of 1 parameters, found 2", None),
    ("the closure of a fold has one parameter", "closures", "order", [("fn(acc, v) { 10 * acc + v }", "fn(v) { v }")],
     "refused order: expected a function of 2 parameters, found 1", None),
    ("the arguments are swapped", "generic_pipeline", "unclipped_gain",
     [(RAW, "map_seq(fn(v) { v * g }, self.readings)")],
     "refused calibrate_raw: a callback that is no closure and no function", None),
    ("a function of another arity", "generic_pipeline", "unclipped_gain",
     [(RAW, "map_seq(self.readings, clamp_reading)")],
     "refused calibrate_raw: expected a function of 1 parameters, found 2", None),
    # escapes
    ("a closure goes into a local", "generic_pipeline", "unclipped_gain",
     [("let scaled = " + RAW, "let f = fn(v: Int) { v * g };\n        let scaled = map_seq(self.readings, f)")],
     LOW, None),
    ("a parameter that holds a closure goes into a local", "closures", "captures",
     [("    xs.map(f)\n", "    let h = f;\n    xs.map(h)\n")],
     "refused map_seq<Int, Int>: the closure f escapes", "safe 3"),
    ("a closure goes into a sequence", "closures", "inferred",
     [("size::<Bool>() == 1", "[fn(x: Int) { x }].len() == 1")],
     "refused inferred: a closure escapes", "safe 3"),
    ("a generic function returns its closure", "closures", "inferred",
     [("fn unused<T>(x: T) -> T {\n    x\n}", "fn unused<T>(f: fn(T) -> T) -> fn(T) -> T {\n    f\n}")],
     "refused unused: a closure escapes", "safe 3"),
    ("a closure is a value of a generic type", "closures", "inferred",
     [("same(self.n, self.n)", "size::<fn(Int) -> Int>() == 1")], "refused inferred: type: type", "safe 3"),
    # inference
    ("one type parameter has two types", "closures", "inferred", [("same(self.n, self.n)", "same(self.n, true)")],
     "refused inferred: type parameter T matched two types", None),
    ("nothing says what the type parameter is", "closures", "inferred", [("size::<Bool>()", "size()")],
     "refused inferred: cannot infer type parameter T for size", None),
    ("the wanted type is gone", "closures", "inferred", [("let o: Option<Int> = nothing()", "let o = nothing()")],
     "refused inferred: cannot infer type parameter T for nothing", None),
    ("an empty sequence says nothing", "closures", "kinds",
     [("map_seq([true, false], fn(b) { if b { g } else { 0 } }) == [g, 0]",
       "map_seq([], fn(b: Bool) { if b { g } else { 0 } }) == []")],
     "refused kinds: untyped: empty sequence", None),
    ("any on a sequence", "closures", "captures",
     [("map_seq([1, 2], fn(v) { v + h }) == [1 + h, 2 + h]", "[1, 2].any(fn(v) { v > 1 })")],
     "safe 3 -", None),
    ("any on a sequence, where no step comes", "closures", "captures",
     [("self.out.all(fn(v) { v < 4 })", "!self.out.any(fn(v: Int) { v >= 4 })")], "safe 3 -", None),
    ("a closure on a set", "closures", "captures", [("self.out.all(fn(v) { v < 4 })", "{1}.all(fn(v) { v < 4 })")],
     "safe 3 -", None),
    # what this lane does not read
    ("a closure between bars", "closures", "captures", [("self.out.all(fn(v) { v < 4 })", "self.out.all(|v| v < 4)")],
     "refused small: a closure between bars", None),
    ("a second file", "closures", "captures", [("fn map_seq<A, B>(", "use helper::one;\n\nfn map_seq<A, B>(")],
     "refused generic functions or callbacks in several files", "safe 3"),
    ("a type parameter with the name of the state", "closures", "captures",
     [("fn unused<T>(x: T) -> T {", "fn unused<State>(x: State) -> State {")],
     "refused unused: a type parameter with the name of a type", "safe 3"),
    ("a generic method", "closures", "captures", [("    fn small(self) -> Bool {", "    fn small<T>(self) -> Bool {")],
     "refused State: a generic method", "safe 3"),
    ("a function is declared twice", "closures", "captures",
     [("fn double(x: Int) -> Int {", "fn size(x: Int) -> Int {\n    x\n}\n\nfn double(x: Int) -> Int {")],
     "refused a function declared twice", "safe 3"),
]


def program(functions: str, body: str) -> str:
    return f"""{functions}
struct S {{ n: Int }}
impl S {{
    action init() -> S {{ S {{ n: 2 }} }}
    action next(self) -> S {{ require self.n < 4; S {{ n: self.n + 1 }} }}
    fn ok(self) -> Bool {{ {body} }}
}}
model m {{ init = S::init; next = S::next; deadlock = false; invariants = [S::ok]; }}
"""


def kind(i: int) -> str:
    """One of 256 different types."""
    return "(" + ", ".join("Bool" if i >> b & 1 else "Int" for b in range(8)) + ")"


def ints(n: int, of: str = "Int") -> str:
    return "(" + ", ".join([of] * n) + ")"


def sizes(n: int, more: str = "") -> str:
    return "[" + ", ".join(f"size::<{kind(i)}>()" for i in range(n)) + more + f"].len() == {n + more.count('::')}"


SIZE = "fn size<T>() -> Int { 1 }\n"
SIZE2 = "fn size2<A, B>() -> Int { 1 }\n"
ID = "fn id<T>(x: T) -> T { x }\n"
MAP = "fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }\n"
WRAP = "fn wrap<T>(x: T, f: fn(T) -> Int) -> Int { [x].map(fn(y: T) -> Int { 3 + f(y) })[0] }"
LONG = "L" * 16
# A constant has the name of a type, and the invariants below give it to a local as well.
P = "struct P { a: Int }\nconst P: Int = 0;\n"
# Two types whose method says which one a name stands for. `Un` is the only value of the first.
UN = ("type U = | Un;\nstruct Z { a: Int }\nstruct W { u: U }\nimpl U { fn low(self) -> Bool { false } }\n"
      "impl Z { fn low(self) -> Bool { true } }\n")
# The same with a constructor of two types, which only the expected type tells apart.
TWO = UN.replace("| Un;", "| un;") + "type V = | un;\n"
FIELDS = "type E = | A | B;\nstruct W { A: E }\ntype T = | C { A: E };\n"
REPEAT = """fn repeat(f: fn(Int) -> Int, n: Int, x: Int) -> Int {
    if n <= 0 { x } else { repeat(f, n - 1, f(x)) }
}
fn double(x: Int) -> Int { x * 2 }
"""
ADDER = "fn adder(n: Int) -> fn(Int) -> Int { fn(x) { n + x } }\n"
MANY, OVER = "safe 3 -", "refused ok: monomorphization limit exceeded for size"
# Name, functions, invariant, result and the engine's if it is not the same.
PROGRAMS = [
    ("recursive callback by name", REPEAT, "repeat(double, 2, self.n) == self.n * 4", MANY, None),
    ("recursive callback keeps its capture", REPEAT,
     "let n = self.n; repeat(fn(x) { x + n }, 2, 0) == n", FALSE, None),
    ("returned callback captures its argument", ADDER,
     "let f = adder(self.n); let g = adder(1); f(2) == self.n + 2 && g(2) == 3", MANY, None),
    ("returned callbacks have different captures", ADDER,
     "let f = adder(self.n); let g = adder(1); f(2) == g(2)", FALSE, None),
    ("returned callback cannot escape into a sequence", ADDER,
     "let f = adder(1); [f].len() == 1", "refused ok: the closure f escapes", "safe 3"),
    ("callback argument captures a local", "fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }\n", """
        let n = self.n; apply(fn(x) { x + n }, 2) == n + 2""", MANY, None),
    ("callback argument called twice", "fn twice(f: fn(Int) -> Int, x: Int) -> Int { f(f(x)) }\n", """
        twice(fn(x) { x + 1 }, self.n) == self.n + 1""", FALSE, None),
    ("callback argument by name", "fn apply(f: fn(Int) -> Int) -> Int { f(1) }\nfn inc(x: Int) -> Int { x + 1 }\n", """
        apply(inc) == 2""", MANY, None),
    ("callback argument faults", "fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }\n", """
        apply(fn(x) { 1 / x }, self.n - 2) == 0""", FAULT, None),
    ("closure local captures before shadowing", "", """
        let n = self.n; let f = fn(x: Int) -> Int { x + n }; let n = 0; f(1) == self.n + 1""", MANY, None),
    ("closure local called twice", "", """
        let f = fn(x: Int) { x + 1 }; f(f(self.n)) == self.n + 1""", FALSE, None),
    ("set all captures a bound", "", "let n = self.n; {1, 2}.all(fn(x) { x <= n })", MANY, None),
    ("set any loses its witness", "", "{2, 3}.any(fn(x) { x == self.n })", FALSE, None),
    ("set all fails on one element", "", "{1, 2}.all(fn(x) { x < 2 })", FALSE, None),
    ("set predicates over no elements", "",
     "let xs: Set<Int> = {}; xs.all(fn(x) { 4 / x > 0 }) && !xs.any(fn(x) { 4 / x > 0 })", MANY, None),
    ("set any stops before a fault", "", "{1, 0}.any(fn(x) { 4 / (1 - x) > 1 })", MANY, None),
    ("set all finds a fault", "", "{1, 0}.all(fn(x) { 4 / x > 0 })", FAULT, None),
    ("sequence any stops at the first witness", "", "[1, 0].any(fn(x) { 4 / x > 0 })", MANY, None),
    ("sequence any faults before a witness", "", "[0, 1].any(fn(x) { 4 / x > 0 })", FAULT, None),
    ("set any calls a named predicate", "fn even(x: Int) -> Bool { x % 2 == 0 }\n", "{1, 2}.any(even)", MANY, None),
    ("128 copies of a function", SIZE, sizes(128), MANY, None),
    ("129 copies of a function", SIZE, sizes(129), OVER, None),
    ("a copy that exists does not count again", SIZE, sizes(128, f", size::<{kind(0)}>(), size::<{kind(127)}>()"),
     MANY, None),
    ("each function has its own 128 copies", SIZE + "fn other<T>() -> Int { 1 }\n", sizes(128, ", other::<Int>()"),
     MANY, None),
    ("types of 255 nodes", SIZE, f"size::<{ints(254)}>() == 1", MANY, None),
    ("types of 256 nodes", SIZE, f"size::<{ints(255)}>() == 1", OVER, None),
    ("two types of 255 nodes", SIZE2, f"size2::<{ints(126)}, {ints(127)}>() == 1", MANY, None),
    ("two types of 256 nodes", SIZE2, f"size2::<{ints(127)}, {ints(127)}>() == 1", OVER + "2", None),
    ("a long name costs two nodes, 255 in all", SIZE + f"struct {LONG} {{ a: Int }}\n",
     f"size::<{ints(127, LONG)}>() == 1", MANY, None),
    ("a long name costs two nodes, 257 in all", SIZE + f"struct {LONG} {{ a: Int }}\n",
     f"size::<{ints(128, LONG)}>() == 1", OVER, None),
    ("the types grow with every call", "fn poly<T>(x: T, n: Int) -> Int "
     "{ if n <= 0 { 0 } else { poly((x, x), n - 1) } }\n", "poly(0, 2) == 0", "refused LIMIT", None),
    ("a function calls its own copy", "fn count<T>(x: T, n: Int) -> Int "
     "{ if n <= 0 { 0 } else { 1 + count(x, n - 1) } }\n", "count(true, 3) == 3", MANY, None),
    ("a value is checked against the type of the copy", ID, "id::<Nat>(0 - 1) == 0 - 1", FAULT, None),
    ("a result is checked against the type of the copy", MAP, "map_seq::<Int, Nat>([1], fn(x) { x - 5 }).len() == 1",
     FAULT, None),
    ("map asks for every element", "", "[1, 0].map(fn(x) { 10 / x })[0] == 10", FAULT, None),
    # Rust takes the first and the third and checks no element. The reader has no such conversion.
    ("a closure reads the integers of a sequence as naturals", "", "[[-1]].any(fn(v: Seq<Nat>) { true })",
     "refused ok: the type of a callback parameter: type mismatch", "safe 3"),
    ("a closure reads the naturals of a sequence as integers", "",
     "let s: Seq<Nat> = [1]; [s].any(fn(v: Seq<Int>) { true })", "refused ok: the type of a closure parameter", None),
    ("a function reads the integers of a sequence as naturals", "fn some(v: Seq<Nat>) -> Bool { true }\n",
     "[[-1]].any(some)", "refused ok: the type of a callback parameter", "safe 3"),
    ("a closure reads a sequence at its own type", "", "[[-1]].any(fn(v: Seq<Int>) { v[0] == -1 })", MANY, None),
    ("fold checks a Nat result", "", "[1].fold(0, fn(t: Int, x: Int) -> Nat { t - x }) == -1", FAULT, None),
    ("fold checks an intermediate Nat", "", "[1, -1].fold(0, fn(t: Int, x: Int) -> Nat { t - x }) == 0", FAULT, None),
    ("fold permits a negative Int", "", "[1].fold(0, fn(t: Int, x: Int) -> Int { t - x }) == -1", MANY, None),
    ("fold permits a positive Nat", "", "[1].fold(0, fn(t: Int, x: Int) -> Nat { t + x }) == 1", MANY, None),
    ("a callback checks Nat before returning Int", MAP,
     "map_seq::<Int, Int>([1], fn(x: Int) -> Nat { 0 - x }) == [-1]", FAULT, None),
    ("a callback that is not asked for does not fault", "fn first<A>(x: A, f: fn(A) -> A) -> A { x }\n",
     "first(1, fn(x) { x / 0 }) == 1", MANY, None),
    ("a closure calls a captured function of its own type", WRAP,
     "wrap(1, fn(k: Int) -> Int { k + 1 }) == 5", MANY, None),
    ("a different captured function changes the result", WRAP,
     "wrap(1, fn(k: Int) -> Int { k + 2 }) == 5", FALSE, None),
    ("a binder does not cover a missing case in a later field", "",
     "match (1, false) { (x, true) => x == 1 }", "unread gap: match is not exhaustive at 165", None),
    ("two callbacks run in the order of the body", "fn two<A>(f: fn(A) -> A, g: fn(A) -> A, x: A) -> A { g(f(x)) }\n",
     "two(fn(x) { x + 1 }, fn(x) { x * 2 }, 3) == 8", MANY, None),
    ("two callbacks are swapped", "fn two<A>(f: fn(A) -> A, g: fn(A) -> A, x: A) -> A { g(f(x)) }\n",
     "two(fn(x) { x * 2 }, fn(x) { x + 1 }, 3) == 8", FALSE, None),
    ("a fold that builds a sequence", "", "[1, 2, 3].fold([0], fn(a, x) { a.push(x) }) == [0, 1, 2, 3]", MANY, None),
    ("a fold of an empty sequence", "", "let e: Seq<Int> = []; e.fold(7, fn(a, x) { 0 }) == 7", MANY, None),
    ("locals with the names of the generic function", MAP,
     "let x = self.n; let f = 3; let xs = 4; map_seq([1], fn(v) { v * 1000 + x * 100 + f * 10 + xs }) "
     "== [1000 + x * 100 + 34]", MANY, None),
    ("a generic function calls one with its own closure", MAP + "fn again<A>(xs: Seq<A>, f: fn(A) -> A) -> Seq<A> "
     "{ map_seq(map_seq(xs, f), f) }\n", "let g = self.n; again([1, 2], fn(x) { x * g }) == [g * g, 2 * g * g]",
     MANY, None),
    ("a plain function with a function for a parameter", "fn use(f: fn(Int) -> Int, x: Int) -> Int { f(x) }\n"
     .replace("use", "ap"), "ap(fn(x) { x + 1 }, 1) == 2", MANY, None),
    ("a generic function as a value", ID + MAP, "map_seq([1], id) == [1]", MANY, None),
    ("generic callback sees a later state", ID + MAP, "map_seq([self.n], id) != [4]", FALSE, None),
    ("generic callback at two signatures", ID + MAP,
     "map_seq([true], id) == [true] && map_seq([self.n], id) == [self.n]", MANY, None),
    ("generic callback takes a result type from its caller",
     "fn empty<T>(x: Int) -> Option<T> { None }\n"
     "fn test(f: fn(Int) -> Option<Bool>) -> Bool { f(1).is_none() }\n", "test(empty)", MANY, None),
    ("generic callback cannot infer a missing type", MAP + "fn first<A, B>(x: A) -> A { x }\n",
     "map_seq([1], first) == [1]", "refused ok: cannot infer type parameter B for first", None),
    ("generic callback has incompatible argument and result types",
     ID + "fn test(f: fn(Int) -> Bool) -> Bool { f(1) }\n", "test(id)",
     "refused ok: type parameter T matched two types", None),
    # what the parameters of a closure bind: the type or the constructor in front of a pattern is no name of theirs
    ("all: a local has the name of the type of a pattern", P,
     "let P = self.n; [P { a: 9 }].all(fn(P { a: q }: P) { P < 3 })", FALSE, None),
    ("map: a local has the name of the type of a pattern", P,
     "let P = self.n; [P { a: 9 }].map(fn(P { a: q }: P) { P + q }) == [9]", FALSE, None),
    ("fold: a local has the name of the type of a pattern", P,
     "let P = self.n; [P { a: 9 }].fold(0, fn(t, P { a: q }: P) { t + P }) == 0", FALSE, None),
    ("a generic function: a local has the name of the type of a pattern", P + MAP,
     "let P = self.n; map_seq([P { a: 9 }], fn(P { a: q }: P) { P }) == [0]", FALSE, None),
    ("the same local, and the claim about it is true", P,
     "let P = self.n; [P { a: 9 }].all(fn(P { a: q }: P) { P + q == self.n + 9 })", MANY, None),
    ("a pattern in a tuple", P, "let P = self.n; [(P { a: 9 }, 1)].all(fn((P { a: q }, r): (P, Int)) { P < 3 })",
     FALSE, None),
    ("a pattern in a pattern", P + "struct Q { p: P }\n",
     "let P = self.n; [Q { p: P { a: 9 } }].all(fn(Q { p: P { a: q } }: Q) { P < 3 })", FALSE, None),
    ("a closure in a closure", P,
     "let P = self.n; [P { a: 9 }].all(fn(P { a: q }: P) { [P { a: q }].all(fn(P { a: r }: P) { P < 3 }) })",
     FALSE, None),
    ("a let with a pattern in a closure", P,
     "let P = self.n; [P { a: 9 }].all(fn(x: P) { let P { a: q } = x; P < 3 })", FALSE, None),
    ("a pattern binds the name of its type", P,
     "let P = self.n; [P { a: 9 }].all(fn(P { a: P }: P) { P == 9 })",
     MANY, None),
    ("a pattern binds the name of its type, in lower case", "struct p { a: Int }\n",
     "let p = self.n; [p { a: 9 }].all(fn(p { a: p }: p) { p == 9 })", MANY, None),
    ("a field without a pattern hides a local", P,
     "let a = self.n; [P { a: 9 }].all(fn(P { a }: P) { a == 9 })", MANY, None),
    ("a local has the name of the constructor of a pattern", "type T = Un(Int);\n",
     "let xs = [Un(1)]; let Un = self.n; xs.all(fn(Un(q): T) { Un < 3 })", 
     "refused ok: pattern: a pattern that binds no name", "refused"),
    # a constructor in a place where every name binds: read as an arm reads it, the name would still be the outer local
    ("a let binds the name of a constructor", UN,
     "let p = (Un, 1); let Un = Z { a: 1 }; let (Un, y) = p; Un.low()", FALSE, None),
    ("a binder binds the name of a constructor", UN,
     "let s = {(Un, 1)}; let Un = Z { a: 1 }; all (Un, y) in s { Un.low() }", FALSE, None),
    ("a closure binds the name of a constructor", UN,
     "let xs = [W { u: Un }]; let Un = Z { a: 1 }; xs.all(fn(W { u: Un }: W) { Un.low() })", FALSE, None),
    ("a callback of an option binds the name of a constructor", UN,
     "let o = Some((Un, 1)); let Un = Z { a: 1 }; o.map(fn((Un, y)) { Un.low() }) == Some(true)", FALSE, None),
    ("a let binds a constructor of two types", TWO,
     "let p = (U::un, 1); let un = Z { a: 1 }; let (un, y) = p; un.low()", FALSE, None),
    # one name twice, first for a value and then where a constructor has it: the engine takes the last one
    ("a let binds a name and then a constructor", TWO,
     "let p = (Z { a: 1 }, U::un); let (un, un) = p; un.low()", "unread gap: repeated name at 345", "invariant"),
    ("a binder binds a name and then a constructor", TWO,
     "all (un, un) in {(Z { a: 1 }, U::un)} { un.low() }", "unread gap: repeated name at 320", "invariant"),
    ("a closure binds a name and then a constructor", TWO,
     "[(Z { a: 1 }, U::un)].all(fn((un, un): (Z, U)) { un.low() })",
     "refused ok: a closure binds a name twice", "invariant"),
    ("a callback of an option binds a name and then a constructor", TWO,
     "Some((Z { a: 1 }, U::un)).map(fn((un, un)) { un.low() }) == Some(true)",
     "refused ok: pattern: repeated name", "invariant"),
    ("a field binds a name and then a constructor", UN + "struct F { Un: Z }\n",
     "let p = (F { Un: Z { a: 1 } }, Un); let (F { Un }, Un) = p; Un.low()", "unread gap: repeated name at 356",
     "invariant"),
    ("a pattern of a closure binds the name of a later parameter", "",
     "[7].fold((1, 5), fn((x, y): (Int, Int), x: Int) { (x, y) }) == (7, 5)",
     "refused ok: a closure binds a name twice", "invariant"),
    ("a failed guard skips the remaining alternatives", "",
     "match (1, 2) { (v, w) | (w, v) if v == 2 => false, _ => true }", MANY, None),
    ("the second alternative binds by name", "",
     "match (false, 1, 2) { (true, v, w) | (false, w, v) => v == 2 && w == 1 }", MANY, None),
    ("a later alternative supplies the guard and the body", "",
     "match (false, 1, 2) { (true, v, w) | (false, w, v) if v == 2 => w == 1, _ => false }", MANY, None),
    ("an alternative cannot change the type of a name", "",
     "match (1, true) { (v, w) | (w, v) => true }", "unread gap: alternatives bind different names at 183", None),
    ("a nested alternative swaps two bindings", "",
     "match Some((false, 1, 2)) { Some((true, v, w) | (false, w, v)) => v == 1, None => true }", FALSE, None),
    # a field without a pattern, whose name a constructor of its type has: in an arm that is the constructor
    ("an arm has a field with the name of a constructor", FIELDS,
     "match (W { A: B }) { W { A } => true, _ => false }", FALSE, None),
    ("an arm has a field with the name of an only constructor", UN + "struct F { Un: U }\n",
     "let Un = Z { a: 1 }; match (F { Un: U::Un }) { F { Un } => !Un.low() }", FALSE, None),
    ("an arm has a field of a variant with the name of a constructor", FIELDS,
     "match (C { A: B }) { C { A } => true, _ => false }", FALSE, None),
    ("an arm has a field with the name None", "struct W { None: Option<Int> }\n",
     "match (W { None: Some(1) }) { W { None } => true, _ => false }", FALSE, None),
    ("a let has a field with the name of a constructor", FIELDS,
     "let W { A } = W { A: B }; A == B", MANY, None),
    ("a let has alternatives", UN, "let (Un | Un) = Un; true", "unread gap: a pattern that binds no name at 306",
     "refused"),
    ("an arm names a constructor", UN, "let u = Un; let Un = Z { a: 1 }; match u { Un => Un.low() }", MANY, None),
    ("the body of a copy has a type error", "fn inc<T>(x: T) -> T { x + 1 }\n", "inc(true)",
     "unread gap: operand types at 23", None),
]


def lean(d: Path, name: str, text: str) -> tuple[int, str]:
    """A timeout stops the run and is never a refusal."""
    (d / f"{name}.lean").write_text(text)
    r = subprocess.run([LEAN, "-j1", "-M8000", "-s262144", "-DwarningAsError=true", "-o", f"{name}.olean",
                        f"{name}.lean"], cwd=d, capture_output=True, text=True, timeout=3600,
                       env=dict(os.environ, LEAN_PATH=f"{d}:{BUILD / 'lib'}"))
    (d / f"{name}.log").write_text(r.stdout + r.stderr)
    return r.returncode, r.stdout + r.stderr


def place(name: str) -> Path:
    return Path("controls/generic" if name == "closures" else "spock/examples")


def export(d: Path, name: str, out: str, edits: list[tuple[str, str]] = []) -> bool:
    """The graph of a source, with some places changed. False if the parser has no graph for it."""
    (d / "src" / place(name)).mkdir(parents=True, exist_ok=True)
    wanted = HERE.glob("*.spock") if name == "closures" else [EXAMPLES / f"{name}.spock"]
    for path in wanted:
        shutil.copy(path, d / "src" / place(name))
    path = d / "src" / place(name) / f"{name}.spock"
    text = path.read_text()
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{name}.spock has {text.count(old)} of {old!r}")
        text = text.replace(old, new)
    path.write_text(text)
    return dump(d / "src", str(place(name) / f"{name}.spock"), d / out)


def dump(cwd: Path, path: str, out: Path) -> bool:
    r = subprocess.run([DUMP, path], cwd=cwd, capture_output=True, timeout=60)
    out.write_bytes(r.stdout)
    return r.returncode == 0 and "root" in json.loads(r.stdout)


def search(d: Path, graph: str, model: str, cert: str) -> str:
    """The line that the search prints, with spaces for tabs."""
    r = subprocess.run([LEAN, "-j1", "--run", OUT / "Run.lean", graph, model, "700", cert], cwd=d,
                       capture_output=True, text=True, timeout=600,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = (r.stdout + r.stderr).strip().splitlines()
    return lines[-1].replace("\t", " ") if lines else "nothing"


def engine(cwd: Path, path: str, model: str) -> str:
    """The outcome of the Rust engine: `safe N`, `refused` before the search, `error` during it, or the failure."""
    r = subprocess.run([SPOCK, "check", path, "--model", model, "--json", "--no-cache", "--max-distinct", "3000"],
                       cwd=cwd, capture_output=True, text=True, timeout=600)
    found = [x for x in map(json.loads, (x for x in r.stdout.splitlines() if x.startswith("{"))) if "outcome" in x]
    if len(found) != 1:
        return "nothing"
    says = found[0]["outcome"]["kind"]
    if says == "ok":
        return f"safe {found[0]['distinct']}"
    return says if says != "error" else "error" if found[0]["distinct"] else "refused"


def words(result: str) -> str:
    """A result of the search in the words of `engine`."""
    says, *rest = result.split(" ")
    if says == "safe":
        return f"safe {rest[0]}"
    if says == "violation":
        failure = next(x for x in rest if x.startswith("["))
        return {"step": "error", "fault": "error", "deadlock": "deadlock", "false": "invariant"}[json.loads(failure)[0]]
    return "refused" if says in ("refused", "unread") else says


def row(name: str, good: bool, seen: str) -> Row:
    return name, "ok" if good else "FAILED", seen


def models() -> list[Row]:
    d = OUT / "models"
    d.mkdir()
    for name in dict.fromkeys(name for name, _ in MODELS):
        export(d, name, f"{name}.json")
        listed = json.loads((d / f"{name}.json").read_text())["models"]
        if sorted(listed) != sorted(m for n, m in MODELS if n == name):
            raise SystemExit(f"MODELS and {name}.spock differ: {listed}")

    def run(job: tuple[tuple[str, str], str]) -> list[Row]:
        (name, model), want = job
        seen = search(d, f"{name}.json", model, f"{name}_{model}.cert.json")
        rows = [row(f"{name}::{model}", seen == want, seen)]
        if SPOCK:
            says = engine(d / "src" / place(name), f"{name}.spock", model)
            rows.append(row(f"engine: {name}::{model}", says == words(want), says))
        return rows

    with ThreadPoolExecutor(limited(6)) as pool:
        return [r for rows in pool.map(run, MODELS.items()) for r in rows]


def plain() -> list[Row]:
    """Every graph of the pinned corpus. One line for each model says if the form is the graph itself."""
    d = OUT / "corpus"
    d.mkdir()
    graphs = corpus(DUMP)
    for i, data in enumerate(graphs.values()):
        (d / f"{i}.json").write_bytes(data)
    (d / "Plain.lean").write_text("""import V11SpecializeSearch
open F0.V11 F0.V11.Search
def main (args : List String) : IO Unit := do
  for path in args do
    let g ← graphFile path
    let same := g.files.all Specialize.plainFile
    let ok := g.models.all fun m => match Specialize.specialize g m with
      | .ok n => n.made == 0 && n.kept.isEmpty && n.graph.files.length == g.files.length
      | .error _ => false
    IO.println s!"{path} {same} {ok}"
""")
    r = subprocess.run([LEAN, "-j1", "--run", "Plain.lean", *(f"{i}.json" for i in range(len(graphs)))], cwd=d,
                       capture_output=True, text=True, timeout=900,
                       env=dict(os.environ, LEAN_PATH=str(BUILD / "lib")))
    lines = [x.split(" ") for x in r.stdout.splitlines()]
    if len(lines) != len(graphs):
        return [row("corpus", False, (r.stdout + r.stderr)[-300:])]
    rows = []
    for name, (_, same, ok) in zip(graphs, lines, strict=True):
        good = same == "false" if name in MIXED else (same, ok) == ("true", "true")
        rows.append(row(f"corpus: {name}", good, "not plain" if same == "false" else "the graph itself"))
    return rows


def theorems(module: str, space: str) -> list[Row]:
    """Compile a file of theorems beside the exported graphs, and audit every theorem in it."""
    d = OUT / "models"
    text = (LANE / f"{module}.lean").read_text()
    names = re.findall(r"^theorem (\w+)", text, re.M)
    code, out = lean(d, module, text)
    if code:
        return [(f"theorems of {module}", "FAILED", out[:300])]
    needs = {n: READERS if re.search("(Bound|Safe|Fails)$", n) else "" for n in names}
    return audit(d, f"{module}Audit", [module], {f"{space}.{n}": needs[n] for n in names})


READERS = "``F0.V11.Specialize.specialize, ``F0.V11.readC"


def audit(d: Path, name: str, modules: list[str], roots: dict[str, str]) -> list[Row]:
    text = "".join(f"import {m}\n" for m in [*modules, "V11Audit"])
    code, out = lean(d, name, text + "".join(
        f'#eval auditRoot ``{n} [{need}] "{n}"\n' for n, need in roots.items()))
    # Lean breaks a long line of the report.
    seen = set(re.findall(r"AUDIT ([\w.']+): axioms \[[^\]]*\], legacy 0/0, search 0/0", " ".join(out.split())))
    return [row(f"audit: {n}", code == 0 and n in seen, "audited" if n in seen else out[:200]) for n in roots]


def soundness() -> list[Row]:
    """Audit every theorem of the modules of this lane, whatever model it is applied to."""
    d = OUT / "soundness"
    d.mkdir()
    rows = []
    for module in ("V11SpecializeRead", "V11SpecializeSem", "V11SpecializeCert"):
        text = (LANE / f"{module}.lean").read_text()
        names = re.findall(r"^theorem ([\w.']+)", text, re.M)
        if len(names) != len(re.findall(r"\btheorem [\w.']+", text)) or not names:
            raise SystemExit(f"{module} has a theorem that the audit does not see")
        rows += audit(d, f"{module}Audit", [module], {f"F0.V11.Specialize.{n}": "" for n in names})
    return rows


def data(model: str) -> str:
    return f"""import V11SpecializeQuote
import CanonicalQuote
{HEADER}
namespace F0.V11.SpecializeControl
open F0.V11.Specialize
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
"""


def proof(says: str, why: str, model: str, scope: str) -> str:
    """A proof of what the search says."""
    if says == "refused":
        return f"theorem root : SilentG graph model := silentG_of_refused (why := {json.dumps(why)}) kernel_rfl%\n"
    text = f"""def normal : Normal := firstOrder% "graph.json" "{model}"
theorem same : specialize graph model = .ok normal := kernel_rfl%
"""
    if says == "unread":
        return text + "theorem root : SilentG graph model := silentG_of_unread same kernel_rfl%\n"
    omitted = [x.split("@") for x in scope.split(",") if x != "-"]
    covers = ".projected [" + ", ".join(f'("{k}", {i})' for k, i in omitted) + "] []" if omitted else ".full"
    text += f"""def program : Program := specialized% "graph.json" "{model}"
def scope : F0.Canonical.Coverage := {covers}
theorem bound : BoundG graph model scope normal ⟨program, []⟩ := ⟨same, kernel_rfl%, kernel_rfl%⟩
"""
    if says == "safe":
        return text + """def states : Tree := tree% "cert.json"
theorem root : SafeG graph model scope :=
  safeG (all := states) bound kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
"""
    return text + """theorem root : ViolationG graph model scope (trace% "cert.json") (failure% "cert.json") :=
  violationG bound kernel_rfl%
"""


def check(d: Path, name: str, model: str, want: str, says: str | None) -> tuple[str, list[Row]]:
    """Search a changed source, compare the result, and prove it. The first part is empty if this fails."""
    seen = search(d, "graph.json", model, "cert.json")
    kind_, *rest = seen.split(" ")
    # The length of a trace is not compared, and a very long name of a copy is cut.
    short = " ".join([kind_, *rest[1:]]) if kind_ == "violation" else seen
    good = "monomorphization limit exceeded for poly" in seen if want == "refused LIMIT" else short == want
    rows = [row(name, good, seen if len(seen) < 200 else "... " + seen[-60:])]
    if says is not None:
        rows.append(row(f"engine: {name}", says == words(seen), says))
    if not good:
        return "", rows
    code, out = lean(d, "Control", data(model) + proof(kind_, " ".join(rest), model, rest[-1])
                     + "end F0.V11.SpecializeControl\n")
    needs = "``F0.V11.Specialize.specialize" if kind_ == "refused" else READERS
    rows += ([(f"proof: {name}", "FAILED", out[:300])] if code
             else audit(d, "ControlAudit", ["Control"], {"F0.V11.SpecializeControl.root": needs}))
    rows[-1] = (f"proof: {name}", *rows[-1][1:])
    return kind_, rows


def compared(rows: list[Row], other: str | None) -> list[Row]:
    """The engine's row, where it is known to say something else."""
    return [row(n, seen == other, f"stricter here: {seen}") if other and n.startswith("engine: ") else (n, r, seen)
            for n, r, seen in rows]


def changed(spec: tuple[str, str, str, list[tuple[str, str]], str, str | None]) -> list[Row]:
    name, file, model, edits, want, other = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    if not (export(d, file, "old.json") and export(d, file, "graph.json", edits)):
        return [(name, "FAILED", "no source")]
    says = engine(d / "src" / place(file), f"{file}.spock", model) if SPOCK else None
    kind_, rows = check(d, name, model, want, says)
    if kind_ in ("safe", "violation"):
        code, out = lean(d, "Old", data(model) + f"""def old : Normal := firstOrder% "old.json" "{model}"
theorem root : specialize graph model = .ok old := kernel_rfl%
end F0.V11.SpecializeControl
""")
        rows.append(row(f"old first-order form: {name}", bool(code) and "(kernel)" in out, "kernel type mismatch"
                        if "(kernel)" in out else out[:200]))
    return compared(rows, other)


def small(spec: tuple[str, str, str, str, str | None]) -> list[Row]:
    name, functions, body, want, other = spec
    d = OUT / re.sub(r"\W+", "_", name)
    d.mkdir()
    (d / "small.spock").write_text(program(functions, body))
    if not dump(d, "small.spock", d / "graph.json"):
        return [(name, "FAILED", "no source")]
    says = engine(d, "small.spock", "m") if SPOCK else None
    return compared(check(d, name, "m", want, says)[1], other)


# The modules of the lane that give a verdict its meaning.
MEANING = ["V11Value", "V11Float", "V11FloatRound", "V11FloatWider", "V11FloatCodec", "V11FloatLiteral",
           "V11Core", "V11Elab", "V11Link", "V11Admit", "V11System", "V11Constrain", "V11Specialize",
           "V11SpecializeRead"]


def meaning() -> list[Row]:
    d = OUT / "meaning"
    d.mkdir()

    def look(name: str, extra: str = "") -> tuple[int, str]:
        allowed = ", ".join(f"`{m}" for m in MEANING)
        return lean(d, name, f"""import V11SpecializeRead
{extra}import Lean.Elab.Command
open Lean
run_cmd
  let more := (← getEnv).header.moduleNames.filter fun m =>
    "V11".isPrefixOf m.toString && !([{allowed}] : List Name).contains m
  unless more.isEmpty do throwError "the verdict rests on {{more}}"
  if (← getEnv).contains `F0.V11.Tree then throwError "the verdict knows certificates"
""")

    code, out = look("Meaning")
    rows = [row("the verdict rests on no proof checker", code == 0, out[:200] or "clean")]
    for module in ("V11SpecializeSem", "V11SpecializeCert", "V11SpecializeQuote", "V11SpecializeSearch"):
        code, out = look(f"With{module}", f"import {module}\n")
        seen = "the verdict rests on" in out and module in out
        rows.append(row(f"the verdict with {module}", bool(code) and seen, "noticed" if seen else out[:200]))
    lean(d, "Search", "import V11SpecializeSearch\ntheorem root : 1 = 1 := rfl\n")
    code, out = lean(d, "SearchAudit", 'import Search\nimport V11Audit\n#eval auditRoot ``root [] "Search"\n')
    seen = "search or second reader" in out
    rows.append(row("audit: search import", bool(code) and seen, "noticed" if seen else out[:200]))
    lean(d, "Axiom", "axiom extra : 1 = 2\ntheorem root : 1 = 2 := extra\n")
    code, out = lean(d, "AxiomAudit", 'import Axiom\nimport V11Audit\n#eval auditRoot ``root [] "Axiom"\n')
    seen = "unexpected axiom extra" in out
    rows.append(row("audit: another axiom", bool(code) and seen, "noticed" if seen else out[:200]))
    return rows


def main() -> None:
    OUT.mkdir()
    (OUT / "Run.lean").write_text("import V11SpecializeSearch\ndef main := F0.V11.Search.mainG\n")
    rows = models() + plain()
    with ThreadPoolExecutor(limited(6)) as pool:
        proved = [pool.submit(theorems, "V11SpecializeTargets", "F0.V11.SpecializeTargets"),
                  pool.submit(theorems, "V11SpecializeControls", "F0.V11.SpecializeControls"),
                  pool.submit(soundness), pool.submit(meaning)]
        sources = [pool.submit(changed, s) for s in SOURCES] + [pool.submit(small, s) for s in PROGRAMS]
        rows += [r for f in sources + proved for r in f.result()]
    if SPOCK:
        rows += shapes.compare(OUT / "shapes", LEAN, BUILD / "lib", dump, engine)
    with (OUT / "controls.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["control", "result", "observed"])
        writer.writerows(rows)
    for r in rows:
        print(*r, sep="\t")
    bad = [r for r in rows if r[1] != "ok"]
    print(f"{len(rows) - len(bad)} of {len(rows)} controls pass")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
