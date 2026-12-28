"""No action uses a `spec fn` through the type that a binder goes over.

As in trait_refusals.py, every source runs through `spock check` and through the reader alone, since the command asks Spock
first and so cannot show what the reader would accept. What Spock rejects gets no verdict, and the other verdicts are the
same, except that the reader refuses the sources in REFUSED."""
from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from typing import TYPE_CHECKING

from worker_limit import limited

if TYPE_CHECKING:
    from exercise import Exercise

MODEL = """{decls}
struct S {{ n: Int }}
impl S {{
    action init() -> S {{ {init} }}
    action next(self) -> S {{ {step} }}
    fn ok(self) -> Bool {{ {ok} }}
{more}}}
model m {{ {entries}init = S::init; next = S::next; invariants = [S::ok]; }}
{after}"""


def case(name: str, decls: str = "", ok: str = "self.n == 0", step: str = "self", init: str = "S { n: 0 }", more: str = "",
         entries: str = "", after: str = "", model: str = "m") -> tuple[str, str, str]:
    return name, MODEL.format(decls=decls, ok=ok, step=step, init=init, more=more, entries=entries, after=after), model


HI = "spec fn one() -> Int { 1 }\nconst HI: Int = one();\ntype R = 0..=HI;\n"
SMALL = "0 <= self.n && self.n <= 1"


def domain(name: str, step: str = "self", decls: str = "", **rest: str) -> tuple[str, str, str]:
    return case(f"domain, {name}", HI + decls, step=step, **{"ok": SMALL, **rest})


GENERIC = """struct Pair<T> {{ left: T, right: T }}
impl<A> Pair<A> {{
    action init() -> Self {{ {init} }}
    action next(self) -> Self {{ {step} }}
    fn equal(self) -> Bool {{ self.left == self.right }}
{more}}}
model m {{ init = Pair::<{of}>::init; next = Pair::<{of}>::next; invariants = [Pair::<{of}>::equal]; }}
"""


def state(name: str, step: str = "self", init: str = "Pair { left: 0, right: 0 }", more: str = "",
          of: str = "R") -> tuple[str, str, str]:
    """A state whose type parameter stands for `of`."""
    return f"state, {name}", HI + "type Q = 0..=1;\n" + GENERIC.format(step=step, init=init, more=more, of=of), "m"


CASES = [
    case("plain"),
    # As the type of a value, a parameter or a field it is no use of one.
    domain("unused"),
    domain("alias", "any x: R { S { n: x } }"),
    domain("struct", "any b: B { S { n: b.x } }", "struct B { x: 0..=HI }"),
    domain("struct of an alias", "any b: B { S { n: b.x } }", "struct B { x: R }"),
    domain("variant", "any v: V { self }", "type V = | A(0..=HI);"),
    domain("named payload", "any v: V { self }", "type V = | A { x: R };"),
    domain("alias of an alias", "any x: Q { S { n: x } }", "type Q = R;"),
    domain("generic alias", "any x: G<Bool> { S { n: x.1 } }", "type G<T> = (T, 0..=HI);"),
    domain("argument", "any x: G<R> { S { n: x.1 } }", "type G<T> = (Bool, T);"),
    domain("option", "any x: Option<R> { self }"),
    domain("tuple", "any x: (Bool, R) { self }"),
    domain("all", "if (all x: R { x >= 0 }) { self } else { self }"),
    domain("choose", "S { n: choose x: R { x == 0 } }"),
    domain("sum", "if (sum x: R { x }) == 1 { self } else { self }"),
    domain("set", "if {x for x: R}.len() == 2 { self } else { self }"),
    domain("sequence", "if [x for x: R].len() == 2 { self } else { self }"),
    domain("map", "if {x -> x for x: R}.len() == 2 { self } else { self }"),
    domain("init", init="any x: R { S { n: x } }"),
    domain("two binders", "any b: Bool, x: R { S { n: x } }"),
    domain("inline", "any x: 0..=HI { S { n: x } }"),
    domain("unused action", more="    action other(self) -> S { any x: R { S { n: x } } }\n"),
    domain("function", "if every() { self } else { self }", "fn every() -> Bool { all x: R { x >= 0 } }"),
    domain("Self", "if T::every() { self } else { self }",
           "struct T { x: R }\nimpl T { fn every() -> Bool { all t: Self { t.x >= 0 } } }"),
    domain("generic function", "if every(low()) { self } else { self }",
           "fn low() -> R { 0 }\nfn every<T>(x: T) -> Bool { all y: T { y == y } }"),
    domain("closure", "if {1}.all(fn(y: Int) { all x: R { x >= 0 } }) { self } else { self }"),
    domain("imported", "any x: domlib::R { S { n: x } }", "use domlib;"),
    domain("annotation", "S { n: { let x: R = 0; x } }"),
    domain("inline annotation", "S { n: { let x: 0..=HI = 0; x } }"),
    domain("parameter", "S { n: same(self.n) }", "fn same(x: R) -> R { x }"),
    domain("result", "S { n: low() }", "fn low() -> R { 0 }"),
    domain("field of a value", "S { n: T { x: 0 }.x }", "struct T { x: R }"),
    domain("invariant", ok="all x: R { x >= 0 && self.n == 0 }"),
    domain("function of an invariant", ok="every() && self.n == 0", decls="fn every() -> Bool { all x: R { x >= 0 } }"),
    domain("other type", "any x: Q { S { n: x } }", "type Q = 0..=1;"),
    case("domain, spec in an alias", "spec fn one() -> Int { 1 }\ntype R = 0..=one();", step="any x: R { S { n: x } }",
         ok=SMALL),
    case("domain, model constant", "spec fn one() -> Int { 1 }\nconst HI: Int;\ntype R = 0..=HI;",
         step="any x: R { S { n: x } }", ok=SMALL, entries="const HI = one(); "),
    domain("inline parameter", "S { n: same(self.n) }", "fn same(x: 0..=HI) -> Int { x }"),
    domain("inline result", "S { n: low() }", "fn low() -> 0..=HI { 0 }"),
    domain("argument that an alias drops", "any x: G<R> { self }", "type G<T> = Bool;"),
    # A binder over the state's type parameter goes over the argument that the model gives.
    state("values"),
    state("other type", "any k: A { Pair { left: k, right: k } }", of="Q"),
    state("init", init="any k: A { Pair { left: k, right: k } }"),
    state("next", "any k: A { Pair { left: k, right: k } }"),
    state("all", "if (all k: A { k == k }) { self } else { self }"),
    state("Self", "any s: Self { self }"),
    state("option", "any x: Option<A> { self }"),
    state("method", "if self.every() { self } else { self }", more="    fn every(self) -> Bool { all k: A { k == k } }\n"),
    state("unused action", more="    action other(self) -> Self { any k: A { self } }\n"),
]
LIBRARIES = {
    "domlib.spock": "spec fn one() -> Int { 1 }\nconst HI: Int = one();\ntype R = 0..=HI;\n",
}
# Spock takes these and the reader does not. No verdict, so none is wrong.
REFUSED = {"domain, inline annotation", "domain, inline parameter", "domain, inline result",
           "domain, argument that an alias drops"}
VERDICTS = {"ok": "verified-full", "invariant": "refuted", "error": "unverified"}


def readings(exercise: Exercise, place: int, case: tuple[str, str, str]) -> tuple[str, str, dict]:
    name, source, model = case
    file = f"domain{place}.spock"
    exercise.place(file, source)
    outcome = exercise.engine_outcome(file, model)
    read = exercise.finite(dict(graph=exercise.graph(file, exercise.home), model=model, consent=True, limit=10000))
    return name, outcome["kind"], read


def spec_domains(exercise: Exercise) -> None:
    for file, source in LIBRARIES.items():
        exercise.place(file, source)
    with ThreadPoolExecutor(limited(4)) as pool:
        rows = list(pool.map(lambda case: readings(exercise, *case), enumerate(CASES)))
    wrong = []
    for name, kind, read in rows:
        want = "unverified" if name in REFUSED else VERDICTS[kind]
        # A refusal is the reader's own, not a failure of the run.
        if read["status"] != want or want == "unverified" and not read["reason"].startswith("unsupported source: "):
            wrong.append((name, kind, read["status"], read.get("reason")))
    assert not wrong, "\n".join(map(str, [f"{len(wrong)} of {len(rows)}", *wrong]))
    # Without this, an engine that rejects everything would agree with a reader that does.
    kinds = Counter(kind for _, kind, _ in rows)
    assert kinds == {"ok": 15, "error": 34}, kinds
