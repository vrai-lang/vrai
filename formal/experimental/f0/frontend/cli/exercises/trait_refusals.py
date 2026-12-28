"""What Spock refuses of pure traits, spec functions and qualified constructors, the reader refuses too.

Every source runs through `spock check` and through the reader alone, since the command asks Spock first and so cannot show
what the reader would accept. What Spock rejects gets no verdict, and the other verdicts are the same, except that the reader
refuses the sources in REFUSED."""
from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from typing import TYPE_CHECKING

from worker_limit import limited

if TYPE_CHECKING:
    from exercise import Exercise

LIFT = "trait Lift { fn lift(self) -> Int; }\nimpl Lift for Int { fn lift(self) -> Int { self + 1 } }\n"
JOIN = ("trait Join { fn join(self, x: Self) -> Self; law idem(a: Self) { a.join(a) == a } }\n"
        "impl Join for Bool { fn join(self, x: Bool) -> Bool { self || x } }\n")
MODEL = """{decls}
struct S {{ n: Int }}
impl S {{
    action init() -> S {{ S {{ n: {init} }} }}
    action next(self) -> S {{ {step} }}
    fn ok(self) -> Bool {{ {ok} }}
{more}}}
model m {{ {entries}init = S::init; next = S::next; invariants = [S::ok]; }}
{after}"""


def case(name: str, decls: str, ok: str = "self.n == 0", step: str = "self", init: str = "0", more: str = "",
         entries: str = "", after: str = "", model: str = "m") -> tuple[str, str, str]:
    return name, MODEL.format(decls=decls, ok=ok, step=step, init=init, more=more, entries=entries, after=after), model


def lifted(name: str, decls: str = "", **rest: str) -> tuple[str, str, str]:
    return case(name, LIFT + decls, **{"ok": "self.n.lift() == 1", **rest})


def conforming(name: str, trait: str, impl: str, ty: str = "Int", decls: str = "") -> tuple[str, str, str]:
    return case(name, f"{decls}\ntrait Lift {{ fn lift(x: {trait}) -> Int; }}\n"
                      f"impl Lift for {ty} {{ fn lift(x: {impl}) -> Int {{ 1 }} }}")


COUNT = "if self.n < 1 { S { n: %s } } else { self }"
STEP = COUNT % "self.n + 1"
SPEC = "spec fn one() -> Int { 1 }\n"
EVENT = "type Event = | Ack { val: Option<Int> } | Pair(Int, Int) | Empty;\nfn missing<T>() -> Option<T> { None }\n"
BOX = "type Box<T> = Int;"


def event(name: str, body: str, decls: str = "", ok: str = "match Event::make() { Ack { val: None } => true, _ => false }"
          ) -> tuple[str, str, str]:
    return case(name, f"{EVENT}{decls}\nimpl Event {{ fn make() -> Event {{ {body} }} }}", ok=ok)


CASES = [
    # A pure trait is a bound and never a type.
    lifted("trait"),
    lifted("trait, wrong", ok="self.n.lift() == 2"),
    lifted("any, parameter", "fn dead(x: any Lift) -> Int { 0 }"),
    lifted("any, result", "fn dead(x: any Lift) -> any Lift { x }"),
    lifted("any, inside a type", "fn dead(x: Set<Option<any Lift>>) -> Int { 0 }"),
    lifted("any, function type", "fn dead(f: fn(any Lift) -> Int) -> Int { 0 }"),
    lifted("any, alias", "type Bad = any Lift;"),
    lifted("any, generic alias", "type Bad<T> = (T, any Lift);"),
    lifted("any, field", "struct Bad { x: any Lift }"),
    lifted("any, constructor", "type Bad = | Bad(any Lift) | Good;"),
    lifted("any, named payload", "type Bad = | Bad { x: any Lift } | Good;"),
    lifted("any, let", "fn dead() -> Int { let x: any Lift = 1; 0 }"),
    lifted("any, closure", "fn dead() -> Bool { {1}.all(fn(x: any Lift) { true }) }"),
    lifted("any, binder", "fn dead() -> Bool { all x: any Lift { true } }"),
    lifted("any, constant", "const BAD: Option<any Lift> = None;"),
    lifted("any, method", "struct T { n: Int }\nimpl T { fn dead(self, x: any Lift) -> Int { 0 } }"),
    lifted("any, action", "struct T { n: Int }\nimpl T { action dead(self, x: any Lift) -> T { self } }"),
    lifted("any, generic function", "fn dead<T>(x: T, y: any Lift) -> Int { 0 }"),
    lifted("any, its own trait", "trait Two { fn two(self, x: any Lift) -> Int; }\n"
                                 "impl Two for Int { fn two(self, x: any Lift) -> Int { 2 } }"),
    case("any, laws", JOIN + "fn dead(x: any Join) -> Int { 0 }"),
    case("law model", JOIN, model="m_laws"),
    # Spock reads every model of the file, also those that are not checked.
    lifted("bound, other model", after="model other { type Lift = Int; }"),
    lifted("bound, other model of this", after="model other { ..m; type Lift = Int; }"),
    lifted("bound, this model", entries="type Lift = Int; "),
    lifted("bound, base", after="model top { ..m; }\n", entries="type Lift = Int; ", model="top"),
    lifted("bound, other model, generic call", "fn same<T>(x: T) -> T { x }", ok="same(self.n.lift()) == 1",
           after="model other { type Lift = Int; }"),
    lifted("any, generic call", "fn same<T>(x: T) -> T { x }\nfn dead(x: any Lift) -> Int { 0 }", ok="same(self.n.lift()) == 1"),
    lifted("other model", after="model other { ..m; }"),
    # The trait's Self is the receiver only where it stands alone.
    conforming("self", "Self", "Int"),
    conforming("self, both", "Self", "Self"),
    conforming("self, inside", "Set<Self>", "Set<Int>"),
    conforming("self, applied to an alias", "Self<Int>", "Box<Int>", "Box", BOX),
    conforming("self, applied in the impl", "Box<Int>", "Self<Int>", "Box", BOX),
    conforming("self, applied in both", "Self<Int>", "Self<Int>", "Box", BOX),
    conforming("self, applied inside", "Set<Self<Int>>", "Set<Box<Int>>", "Box", BOX),
    conforming("self, applied to an option", "Self<Int>", "Option<Int>", "Option"),
    conforming("self, before a member", "Self::T", "Int::T"),
    # An impl is for a type, so for no generic one without its arguments.
    conforming("impl, struct", "Self", "D", "D", "struct D { n: Int }"),
    conforming("impl, alias", "Self", "D", "D", "type D = Int;"),
    conforming("impl, generic alias", "Int", "Int", "Box", BOX),
    conforming("impl, generic struct", "Int", "Int", "Box", "struct Box<T> { x: T }"),
    conforming("impl, option", "Int", "Int", "Option"),
    conforming("impl, set", "Int", "Int", "Set"),
    conforming("impl, no type", "Int", "Int", "Nope"),
    conforming("impl, option as self", "Self", "Option", "Option"),
    conforming("impl, variant", "Self", "D", "D", "type D = | Up | Down;"),
    conforming("impl, string", "Self", "String", "String"),
    conforming("impl, bits", "Self", "u8", "u8"),
    conforming("impl, type parameter", "Int", "Int", "T", BOX),
    case("inherent impl, generic alias", BOX + "\nimpl Box { fn f() -> Int { 1 } }"),
    case("inherent impl, option", "impl Option { fn f() -> Int { 1 } }"),
    case("inherent impl, no type", "impl Nope { fn f() -> Int { 1 } }"),
    case("inherent impl, no type and no function", "impl Nope { }"),
    case("inherent impl, result", "impl Result { fn f() -> Int { 1 } }"),
    case("inherent impl, bits", "impl u8 { fn f() -> Int { 1 } }"),
    case("inherent impl, number", "impl Int { fn f(self) -> Int { 1 } }"),
    case("inherent impl, generic struct", "struct Box<T> { x: T }\nimpl<T> Box<T> { fn f(self) -> Int { 1 } }"),
    case("inherent impl, generic struct without arguments", "struct Box<T> { x: T }\nimpl Box { fn f() -> Int { 1 } }"),
    case("inherent impl, generic variant", "type Box<T> = | Full(T) | Empty;\nimpl Box { fn f() -> Int { 1 } }"),
    case("inherent impl, alias", "type D = Int;\nimpl D { fn f() -> Int { 1 } }"),
    # A spec function has no place in an action, however it gets there.
    case("spec, invariant", SPEC, ok="self.n < one()", ),
    case("spec, invariant wrong", SPEC, ok="self.n < one()", step=STEP),
    case("spec, next", SPEC, ok="self.n <= 1", step=COUNT % "one()"),
    case("spec, init", SPEC, ok="self.n <= 1", init="one()"),
    case("spec, next, through a function", SPEC + "fn two() -> Int { one() }", ok="self.n <= 1", step=COUNT % "two()"),
    case("spec, function in an invariant", SPEC + "fn two() -> Int { one() }", ok="self.n < two()"),
    case("spec, next, through a constant", SPEC + "const C: Int = one();", ok="self.n <= 1", step=COUNT % "C"),
    case("spec, constant in an invariant", SPEC + "const C: Int = one();", ok="self.n < C"),
    case("spec, unused action", SPEC, more="    action other(self) -> S { S { n: one() } }\n"),
    case("spec, dead branch", SPEC, step="if false { S { n: one() } } else { self }"),
    case("spec, closure in an action", SPEC, step="if {1}.all(fn(x: Int) { x == one() }) { self } else { self }"),
    case("spec, method", "", more="    spec fn one(self) -> Int { 1 }\n", ok="self.n <= 1", step=COUNT % "self.one()"),
    case("spec, method in an invariant", "", more="    spec fn one(self) -> Int { 1 }\n", ok="self.n < self.one()"),
    case("spec, called action", SPEC, ok="self.n <= 1", step="self.other()",
         more="    action other(self) -> S { " + COUNT % "one()" + " }\n"),
    case("spec, generic", "spec fn same<T>(x: T) -> T { x }", ok="self.n <= 1", step=COUNT % "same(1)"),
    case("spec, generic in an invariant", "spec fn same<T>(x: T) -> T { x }", ok="same(self.n) == 0"),
    case("spec, model constant", SPEC + "const C: Int;", ok="self.n <= 1", step=COUNT % "C", entries="const C = one(); "),
    case("spec, derived field", SPEC + "struct D { n: Int, two: Int = one() }", ok="self.n <= 1", step=COUNT % "D { n: 0 }.two"),
    case("spec, derived field in an invariant", SPEC + "struct D { n: Int, two: Int = one() }", ok="self.n < D { n: 0 }.two"),
    case("spec, constant as a field", SPEC + "const n: Int = one();", ok="self.n <= 1", step="S { n }"),
    case("spec, enabled", SPEC, ok="enabled(S::other(self))", more="    action other(self) -> S { S { n: one() } }\n"),
    case("spec, static method", "struct D { n: Int }\nimpl D { spec fn one() -> Int { 1 } }", ok="self.n <= 1",
         step=COUNT % "D::one()"),
    case("spec, callback", SPEC + "spec fn odd(x: Int) -> Bool { x == 1 }", ok="self.n == 0",
         step="if {1}.all(odd) { self } else { self }"),
    case("spec, value of a generic call", SPEC + "fn same<T>(x: T) -> T { x }", ok="self.n <= 1", step=COUNT % "same(one())"),
    case("spec, generic function that uses one", SPEC + "fn more<T>(x: T) -> Int { one() }", ok="self.n <= 1",
         step=COUNT % "more(true)"),
    case("spec, model constant in an invariant", SPEC + "const C: Int;", ok="self.n < C", entries="const C = one(); "),
    case("spec, choice in an action", SPEC, ok="self.n <= 1", step="any x in {one()} { S { n: x } }"),
    case("spec, local of that name", SPEC, step="let one = self.n; S { n: one }"),
    case("spec, method of that name", SPEC + "struct D { n: Int }\nimpl D { fn one(self) -> Int { 0 } }",
         step="S { n: D { n: 0 }.one() }"),
    case("spec, trait in an action", "trait Up { spec fn up(self) -> Int; }\n"
         "impl Up for Int { spec fn up(self) -> Int { self + 1 } }", ok="self.n <= 1", step=COUNT % "self.n.up()"),
    case("spec, trait in an invariant", "trait Up { spec fn up(self) -> Int; }\n"
         "impl Up for Int { spec fn up(self) -> Int { self + 1 } }", ok="self.n.up() == 1"),
    case("spec, trait through a function", "trait Up { spec fn up(self) -> Int; }\n"
         "impl Up for Int { spec fn up(self) -> Int { self + 1 } }\nfn two(x: Int) -> Int { x.up() }",
         ok="self.n <= 1", step=COUNT % "two(self.n)"),
    case("spec, another action's name", SPEC, ok="self.n < one()", step="let n = self.n; S { n: n }"),
    # Self names the receiver alone, or in front of a function.
    event("self constructor, record", "Self::Ack { val: None }"),
    event("self constructor, generic call", "Self::Ack { val: missing() }"),
    event("self constructor, bare", "Self::Empty", ok="Event::make() == Event::Empty"),
    event("self constructor, call", "Self::Pair(1, 2)", ok="Event::make() == Event::Pair(1, 2)"),
    event("self constructor, pattern", "match Event::Empty { Self::Empty => Event::Ack { val: None }, _ => Event::Empty }"),
    event("self constructor, record pattern",
          "let e = Event::Ack { val: None }; match e { Self::Ack { val: None } => Event::Ack { val: None }, _ => Event::Empty }"),
    event("constructor", "Event::Ack { val: missing() }"),
    event("alias constructor", "E::Ack { val: missing() }", "type E = Event;"),
    event("alias called Self", "Self::Ack { val: missing() }", "type Self = Event;"),
    event("self function", "Self::other()", "impl Event { fn other() -> Event { Event::Ack { val: None } } }"),
    event("function", "Event::other()", "impl Event { fn other() -> Event { Event::Ack { val: None } } }"),
    event("alias function", "E::other()", "type E = Event;\nimpl Event { fn other() -> Event { Event::Ack { val: None } } }"),
    case("self action", "", step="Self::other(self)", more="    action other(self) -> S { self }\n"),
    case("self action, enabled", "", ok="enabled(Self::other(self))", more="    action other(self) -> S { self }\n"),
    case("self callback", "", ok="{1}.all(Self::odd)", more="    fn odd(x: Int) -> Bool { x == 1 }\n"),
    case("callback", "", ok="{1}.all(S::odd)", more="    fn odd(x: Int) -> Bool { x == 1 }\n"),
    case("self literal", "", step="Self { n: self.n }"),
    case("self function in a closure", "", ok="{1}.all(fn(x: Int) { Self::odd(x) })",
         more="    fn odd(x: Int) -> Bool { x == 1 }\n"),
    case("self function in a closure, generic call", "fn same<T>(x: T) -> T { x }",
         ok="[1].map(fn(x: Int) { Self::odd(same(x)) }) == [true]", more="    fn odd(x: Int) -> Bool { x == 1 }\n"),
    case("function in a closure, generic call", "fn same<T>(x: T) -> T { x }",
         ok="[1].map(fn(x: Int) { S::odd(same(x)) }) == [true]", more="    fn odd(x: Int) -> Bool { x == 1 }\n"),
    case("self function, generic call", "fn same<T>(x: T) -> T { x }", ok="Self::odd(same(1))",
         more="    fn odd(x: Int) -> Bool { x == 1 }\n"),
]
CASES += [
    case("imported self constructor", "use selflib;", ok="selflib::Event::make() == selflib::Event::Empty"),
    case("imported constructor", "use eventlib;", ok="eventlib::Event::make() == eventlib::Event::Empty"),
    case("imported spec, next", "use speclib;", ok="self.n <= 1", step=COUNT % "speclib::one()"),
    case("imported spec, next, through a function", "use speclib;", ok="self.n <= 1", step=COUNT % "speclib::two()"),
    case("imported spec, invariant", "use speclib;", ok="self.n < speclib::one()"),
    case("imported impl, no type", "use nolib;", ok="self.n < nolib::one()"),
]
LIBRARIES = {
    "selflib.spock": "type Event = | Full | Empty;\n"
                     "impl Event { fn make() -> Event { Self::Empty } }\n",
    "eventlib.spock": "type Event = | Full | Empty;\nimpl Event { fn make() -> Event { Event::Empty } }\n",
    "speclib.spock": "spec fn one() -> Int { 1 }\nfn two() -> Int { one() }\n",
    "nolib.spock": "fn one() -> Int { 1 }\nimpl Nope { fn f() -> Int { 1 } }\n",
    "marklib.spock": "fn mark() -> Int { 0 }\n",
    "doorlib.spock": "type Door = | A | B;\n",
}
# A generic function beside an import takes a source to the linker of the files with generic functions.
SAME = "fn same<T>(x: T) -> T { x }\n"
# Sources that Spock takes and the reader does not. No verdict, so none is wrong.
CASES += [
    # With arguments, `Self` is neither the receiver nor an alias of that name.
    case("self with an argument", "type Self<T> = Option<T>;\nstruct F { x: Int }\n"
         "impl F { fn f(self) -> Self<Int> { None } }", ok="F { x: 1 }.f().is_none()"),
    case("linked, self before a member", "use marklib;\n" + SAME + "type Self = | Tag(Int) | Other;",
         ok="Self::Tag(same(1)) == Self::Tag(2)", more="    fn Tag(x: Int) -> Bool { true }\n"),
    case("linked, alias before a member", "use marklib;\n" + SAME + "type Color = | Red(Int) | Blue;\n"
         "type Hue = Color;\nimpl Color { fn Red(x: Int) -> Bool { true } }", ok="Hue::Red(same(1)) == Hue::Red(2)"),
    case("linked, an imported type as Self", "use doorlib::{Door as Self};\n" + SAME, ok="S::take(S { n: same(0) })",
         more="    fn take(x: Self) -> Bool { true }\n"),
]
REFUSED = {"impl, generic struct", "impl, option", "impl, set", "impl, option as self", "spec, generic in an invariant",
           "spec, local of that name", "linked, self before a member", "linked, alias before a member"}
VERDICTS = {"ok": "verified-full", "invariant": "refuted", "error": "unverified"}


def readings(exercise: Exercise, place: int, case: tuple[str, str, str]) -> tuple[str, str, dict]:
    name, source, model = case
    file = f"trait{place}.spock"
    exercise.place(file, source)
    outcome = exercise.engine_outcome(file, model)
    read = exercise.finite(dict(graph=exercise.graph(file, exercise.home), model=model, consent=True, limit=10000))
    return name, outcome["kind"], read


def trait_refusals(exercise: Exercise) -> None:
    for file, source in LIBRARIES.items():
        exercise.place(file, source)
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
    assert kinds == {"ok": 39, "error": 81, "invariant": 4}, kinds

    # Spock's dump has no law model for a file that it rejects, so name the model for the reader by hand.
    for bad in ["fn dead(x: any Join) -> Int { 0 }", "model other { type Join = Bool; }"]:
        for extra, status in [("", "verified-full"), (bad, "unverified")]:
            _, source, _ = case("laws", JOIN, after=extra)
            exercise.place("forged.spock", source)
            graph = exercise.graph("forged.spock", exercise.home)
            names = [m for m in graph["models"] if not m.endswith("_laws")]
            graph = dict(graph, models=names + [f"{m}_laws" for m in names])
            result = exercise.finite(dict(graph=graph, model="m_laws", consent=False, limit=10000))
            assert result["status"] == status, (extra, result)
            assert status != "unverified" or "pure trait" in result["reason"], (extra, result)
