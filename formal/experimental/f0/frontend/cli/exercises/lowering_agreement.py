"""The Lean reader and Spock's lowering on forms where the written source decides the type or the refusal.

Every source runs through `spock check` and through the reader alone. What Spock rejects gets no verdict from the
reader, and the other verdicts are the same, except that the reader refuses the sources in REFUSED."""
from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from typing import TYPE_CHECKING

from worker_limit import limited

if TYPE_CHECKING:
    from exercise import Exercise

MODEL = """{decls}
struct S {{ x: {ty} }}
impl S {{
    action init() -> S {{ S {{ x: {init} }} }}
    action next(self) -> S {{ self }}
    fn ok(self) -> Bool {{ {ok} }}
}}
model m {{ init = S::init; next = S::next; invariants = [S::ok]; }}
"""
WIDE = "type Pick<u8> = u8;\n"
LIB = """const C: Int = 1;
struct Box { x: Int }
type Alias = Box;
impl Box { fn mk() -> Box { Box { x: 1 } } }
fn only(n: Int) -> Set<Int> { {n} }
"""
TO_NAT = "const C: Int = 1;\nconst D: Nat = 1;\nfn one() -> Int { 1 }\nimpl Nat { fn to_nat(self) -> Int { 0 } }"
BOX = "struct Box { x: Int }\ntype Alias = Box;\ntype Id<T> = T;\ntype Chain = Id<Box>;"
SUM = "type V = | A(Int) | B { n: Int }\ntype W = V;\ntype Id<T> = T;\ntype U = Id<V>;"
NATS = ("const NEG: Int = -1;\nstruct Holds { n: Nat }\nfn take(n: Nat) -> Nat { n }\ntype P = | At(Nat) | Off")


def alias(name: str, param: str, arg: str, ok: str, init: str = "0", decls: str = "") -> tuple:
    return name, f"type Pick<{param}> = {param};\n{decls}", f"Pick<{arg}>", init, ok


def nat(expr: str) -> tuple:
    return f"nat {expr}", TO_NAT, "Nat", "1", f"({expr}).to_nat() == 0"


def value(name: str, decls: str, ok: str, ty: str = "Int", init: str = "0") -> tuple:
    return name, decls, ty, init, ok


def dead(expr: str, ty: str = "Nat") -> tuple:
    """`expr` stands where nothing evaluates it."""
    return f"dead {expr}: {ty}", NATS, "Nat", "0", f"if self.x == 0 {{ true }} else {{ let y: {ty} = {expr}; y == y }}"


def unread(expr: str) -> tuple:
    return f"dead {expr}", NATS, "Nat", "0", f"if self.x == 0 {{ true }} else {{ {expr} }}"


CASES = [
    *(alias(f"alias {p} is {a}", p, a, "!self.x > 0") for p, a in
      (("u8", "i8"), ("u16", "i16"), ("u32", "i32"), ("u64", "i64"))),
    *(alias(f"alias {p} is {a}, true", p, a, "!self.x < 0") for p, a in (("u8", "i8"), ("i64", "i8"))),
    alias("alias i8 is u8", "i8", "u8", "!self.x < 0"),
    alias("alias u16 is u8, too large", "u16", "u8", "self.x > 0", init="300"),
    alias("alias u8 is Bool, 0", "u8", "Bool", "let x: Pick<Bool> = 0; x == 0", "true"),
    alias("alias u8 is Bool", "u8", "Bool", "let x: Pick<Bool> = self.x; x", "true"),
    alias("alias u8 is Int", "u8", "Int", "!self.x == 255"),
    alias("alias f64 is Int", "f64", "Int", "self.x + 1 == 1"),
    ("alias u8 in a tuple", "type Pick<u8> = (u8, Bool);", "Pick<i8>", "(0, true)", "!self.x.0 > 0"),
    ("alias u8 through another", "type Pick<u8> = u8;\ntype Two<u8> = (Pick<u8>, u8);", "Two<i8>", "(0, 0)",
     "!self.x.0 < 0 && !self.x.1 < 0"),
    ("alias u8 in Set", "type Pick<u8> = Set<u8>;", "Pick<i8>", "{0}", "all y in self.x { !y > 0 }"),
    ("function over u8", "fn keep<u8>(x: u8) -> u8 { x }", "i8", "0", "!keep(self.x) > 0"),
    ("function over u8, let", "fn keep<u8>(x: u8) -> u8 { let y: u8 = x; y }", "i8", "0", "!keep(self.x) < 0"),
    ("function over u8 with an alias", "type Pick<u8> = u8;\nfn keep<u8>(x: Pick<u8>) -> u8 { x }", "i8", "0",
     "!keep(self.x) > 0"),
    ("function over f32", "fn keep<f32>(x: f32) -> Bool { f32::nan() == f32::nan() }", "Int", "0", "keep(self.x)"),
    *(nat(e) for e in (
        "self.x + C", "C + self.x", "self.x * (1 + 1)", "self.x / C", "self.x % C", "self.x + (2 - 1)",
        "self.x + (-(-1))", "self.x + 1", "1 + self.x", "self.x * 2",
        "self.x + { let y = 1; y }", "self.x + { let y = 1; 2 }", "self.x + (if true { 1 } else { 2 })",
        "self.x + (1, 2).0", "self.x + [1][0]", "self.x + one()", "self.x + D", "D + C", "D + 1", "self.x + D * 2",
        "self.x + self.x", "(self.x + 1) + 1", "self.x + (1 + 1)", "self.x + -0", "1 + 1", "self.x + C + 1",
        "self.x + match 1 { _ => 1 }", "self.x - 1")),
    value("domain, map", "", "{ (a, b, c) -> a + b + c for (a, b) in {(1, 2)}, c in {a} }[(1, 2, 1)] == 4"),
    value("domain, set", "", "{ a + c for (a, b) in {(1, 2)}, c in {a} } == {2}"),
    value("domain, sequence", "", "[a + c for (a, b) in [(1, 2)], c in [a]] == [2]"),
    value("domain, all", "", "all (a, b) in {(1, 2)}, c in {a} { c == 1 }"),
    value("domain, exists", "", "exists (a, b) in {(1, 2)}, c in 0..b { c == 1 }"),
    value("domain, two later", "", "all (a, b) in {(1, 2)}, d in {3}, c in {a} { c == 1 }"),
    value("domain, nested part", "", "all ((a, b), e) in {((1, 2), 3)}, c in {b} { c == 2 }"),
    value("domain, folded away", "", "all (a, b) in {(1, 2)}, c in (if true { {1} } else { {a} }) { c == 1 }"),
    value("domain, field name", BOX, "all (x, b) in {(1, 2)}, c in {Box { x }} { c.x == 1 }"),
    value("domain, tuple later", "", "all (a, b) in {(1, 2)}, (c, d) in {(a, 1)} { c == 1 }"),
    value("domain, call", "fn up(n: Int) -> Set<Int> { {n} }", "all (a, b) in {(1, 2)}, c in up(a) { c == 1 }"),
    value("domain, whole", "", "all p in {(1, 2)}, c in {p.0} { c == 1 }"),
    value("domain, own", "", "all (a, b) in {(1, 2)}, c in {3} { a + b == c }"),
    value("domain, hidden", "", "all (a, b) in {(1, 2)}, a in {5}, c in {a} { c == 5 }"),
    value("domain, inner", "", "all (a, b) in {(1, 2)} { all c in {a} { c == 1 } }"),
    value("domain, inner name", "", "all (a, b) in {(1, 2)}, c in { a for a in {7} } { c == 7 }"),
    ("domain, any", "", "Int", "1 } }\n    action other() -> S { any (a, b) in {(1, 2)}, c in {a} { S { x: c }",
     "!enabled(S::other()) || true"),
    value("made", "fn made(b: Bool) -> Nat { if b { -1 } else { 0 } }", "made(false) == 0"),
    value("action, alias", "type Own = S;", "enabled(Own::next(self))"),
    value("action, struct", "", "enabled(S::next(self))"),
    ("linked alias u8 is i8", "use lowwide;", "lowwide::Pick<i8>", "0", "!self.x > 0"),
    ("linked alias u8 is i8, copied", "use lowwide;\nfn id<T>(x: T) -> T { x }", "lowwide::Pick<i8>", "0", "!id(self.x) > 0"),
    value("linked literal, alias", "use lowlib;", "lowlib::Alias { x: 1 }.x == 1"),
    value("linked literal, struct", "use lowlib;", "lowlib::Box { x: 1 }.x == 1"),
    value("linked literal, alias of it", "use lowlib;\ntype Here = lowlib::Box;", "Here { x: 1 }.x == 1"),
    value("linked arm, alias", "use lowlib;", "match (lowlib::Box { x: 1 }) { lowlib::Alias { x } => x == 1 }"),
    value("linked function, alias", "use lowlib;", "lowlib::Alias::mk().x == 1"),
    value("linked function, struct", "use lowlib;", "lowlib::Box::mk().x == 1"),
    value("linked domain", "use lowlib;", "{ a + c for (a, b) in {(1, 2)}, c in lowlib::only(a) } == {2}"),
    value("linked constant", "use lowlib;\nimpl Nat { fn to_nat(self) -> Int { 0 } }", "(self.x + lowlib::C).to_nat() == 0",
          "Nat", "1"),
    value("literal, alias", BOX, "let b = Alias { x: 1 }; b.x == 1"),
    value("literal, chain", BOX, "let b = Chain { x: 1 }; b.x == 1"),
    value("literal, struct", BOX, "let b = Box { x: 1 }; b.x == 1"),
    value("literal, wanted", BOX, "let b: Alias = Alias { x: 1 }; b.x == 1"),
    value("literal, typed as alias", BOX, "let b: Alias = Box { x: 1 }; b.x == 1"),
    value("update, alias", BOX, "let b = Box { x: 1 }; Alias { ..b }.x == 1"),
    value("update, struct", BOX, "let b = Box { x: 1 }; Box { ..b }.x == 1"),
    value("try, alias", BOX + "\nfn miss() -> Option<Int> { None }\nfn mk() -> Option<Box> { Some(Alias { x: miss()? }) }",
          "mk().is_none()"),
    value("arm, alias", BOX, "match (Box { x: 1 }) { Alias { x } => x == 1 }"),
    value("arm, struct", BOX, "match (Box { x: 1 }) { Box { x } => x == 1 }"),
    value("let, alias", BOX, "let Alias { x } = Box { x: 1 }; x == 1"),
    value("let, struct", BOX, "let Box { x } = Box { x: 1 }; x == 1"),
    value("binder, alias", BOX, "all (Alias { x }, y) in {(Box { x: 1 }, 2)} { x < y }"),
    value("arm, alias inside", BOX, "match Some(Box { x: 1 }) { Some(Alias { x }) => x == 1, None => false }"),
    value("Self as an alias", "struct Box { x: Int }\ntype Self = Box;\nfn mk() -> Int { Self { x: 1 }.x }", "mk() == 1"),
    value("Self literal", "", "Self { x: 0 } == self"),
    value("Self pattern", "", "let Self { x } = self; x == 0"),
    value("constructor, alias", SUM, "W::A(1) == V::A(1)"),
    value("constructor, chain", SUM, "U::A(1) == V::A(1)"),
    value("named constructor, alias", SUM, "W::B { n: 1 } == V::B { n: 1 }"),
    value("constructor arm, alias", SUM, "match (V::B { n: 1 }) { W::B { n } => n == 1, W::A(_) => false }"),
    value("function, alias", BOX + "\nimpl Box { fn mk() -> Box { Box { x: 1 } } }", "Alias::mk().x == 1"),
    value("function, chain", BOX + "\nimpl Box { fn mk() -> Box { Box { x: 1 } } }", "Chain::mk().x == 1"),
    value("callback, alias", BOX + "\nimpl Box { fn up(n: Int) -> Int { n + 1 } }", "{1}.map(Alias::up) == {2}"),
    value("impl, alias", BOX + "\nimpl Alias { fn up(self) -> Int { 1 } }", "Box { x: 1 }.up() == 1"),
    *(dead(e) for e in ("-1", "-(-1)", "-0", "NEG", "0 - 1", "if self.x == 1 { -1 } else { 0 }",
                        "match self.x { 1 => -1, _ => 0 }", "take(-1)", "Holds { n: -1 }.n", "{ let z = 1; -1 }",
                        "Some(1).unwrap_or(-1)", "[self.x][-1]", "-9223372036854775808")),
    *(dead(e, t) for e, t in (
        ("Some(-1)", "Option<Nat>"), ("{-1}", "Set<Nat>"), ("[-1]", "Seq<Nat>"), ("(1, -1)", "(Nat, Nat)"),
        ("{-1 -> 1}", "Map<Nat, Int>"), ("{1 -> -1}", "Map<Nat, Nat>"), ("P::At(-1)", "P"), ("Ok(-1)", "Result<Nat, Int>"),
        ("{ -1 for i in {1} }", "Set<Nat>"), ("[ -1 for i in [1] ]", "Seq<Nat>"), ("{ i -> -1 for i in {1} }", "Map<Int, Nat>"),
        ("{ i for i in {-1} }", "Set<Nat>"), ("{NEG}", "Set<Nat>"), ("-1", "Int"), ("{1} | {-1}", "Set<Nat>"),
        ("{NEG} | {1} | {-1}", "Set<Nat>"), ("{1} | {NEG}", "Set<Nat>"), ("{1} - {-1}", "Set<Nat>"),
        ("{1} & {-1}", "Set<Nat>"), ("[1] ++ [-1]", "Seq<Nat>"), ("[1].map(fn(i) -> Nat { -1 })", "Seq<Nat>"))),
    *(unread(e) for e in (
        "{self.x} == {-1}", "-1 in {self.x}", "[self.x].push(-1).len() == 2", "[self.x].update(0, -1).len() == 1",
        "{self.x -> self.x}.update(-1, 1).len() == 2", "{self.x -> self.x}.update(1, -1).len() == 2",
        "{self.x -> self.x}.contains_key(-1)", "{self.x -> self.x}[-1] == 1", "{self.x -> self.x}.remove(-1).len() == 1",
        "{(self.x, self.x)}.reachable(-1).len() == 1", "{(self.x, self.x)}.reachable({-1}).len() == 1",
        "{(self.x, self.x)}.rclosure({-1}).len() == 1", "Some(self.x).unwrap_or(-1) == 1", "self.x == -1", "self.x < -1",
        "match self.x { -1 => true, _ => false }",
        "(if self.x == 1 { self.x } else { -1 }) == 0",
        "{self.x} - {-1} == {}", "S { x: -1 } == self", "S { ..self, x: -1 } == self", "Some(self.x) == Some(-1)")),
]


# Sources that Spock takes and the reader does not. No verdict, so none is wrong.
REFUSED = {"function over u8", "function over u8, let", "domain, inner name", "linked alias u8 is i8", "linked constant",
           "impl, alias"}
VERDICTS = {"ok": "verified-full", "invariant": "refuted", "error": "unverified"}


def readings(exercise: Exercise, place: int, case: tuple) -> tuple[str, str, dict]:
    name, decls, ty, init, ok = case
    file = f"lowered{place}.spock"
    exercise.place(file, MODEL.format(decls=decls, ty=ty, init=init, ok=ok))
    outcome = exercise.engine_outcome(file, "m")
    read = exercise.finite(dict(graph=exercise.graph(file, exercise.home), model="m", consent=True, limit=10000))
    print(name, outcome["kind"], outcome.get("message", ""), read["status"], read.get("reason", ""), sep="\t", flush=True)
    return name, outcome["kind"], read


def lowering_agreement(exercise: Exercise) -> None:
    exercise.place("lowlib.spock", LIB)
    exercise.place("lowwide.spock", WIDE)
    with ThreadPoolExecutor(limited(4)) as pool:
        rows = list(pool.map(lambda case: readings(exercise, *case), enumerate(CASES)))
    wrong = []
    for name, kind, read in rows:
        want = "unverified" if name in REFUSED else VERDICTS[kind]
        # A refusal is the reader's own, not a failure of the run.
        if read["status"] != want or want == "unverified" and not read["reason"].startswith("unsupported source: "):
            wrong.append((name, kind, read))
    assert not wrong, wrong
    # Without this, an engine that rejects everything would agree with a reader that does.
    kinds = Counter(kind for _, kind, _ in rows)
    assert kinds == {"invariant": 29, "ok": 60, "error": 68}, kinds
