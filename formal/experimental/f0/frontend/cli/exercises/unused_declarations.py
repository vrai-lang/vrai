"""Spock reads every declaration of a source, used or not, and the reader refuses what Spock rejects there.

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


NET = ("trait Net { fn send(&self, x: Int) -> Self; }\nstruct Q { n: Int }\n"
       "impl Net for Q { fn send(&self, x: Int) -> Q { Q { n: x } } }\n")

CASES = [
    case("plain"),
    # Types that nothing uses.
    case("alias, unknown", "type Bad = Ghost;"),
    case("alias, Self", "type Bad = Self;"),
    case("alias, inside a set", "type Bad = Set<Ghost>;"),
    case("alias, inside a tuple", "type Bad = (Int, Ghost);"),
    case("alias, inside a function type", "type Bad = fn(Ghost) -> Int;"),
    case("alias, generic", "type Bad<T> = Ghost;"),
    case("alias, generic, two of a name", "type Bad<T, T> = Int;"),
    case("alias, argument count", "type Bad = Option<Int, Int>;"),
    case("alias, set without argument", "type Bad = Set;"),
    case("alias, argument of Int", "type Bad = Int<Bool>;"),
    case("alias, of itself", "type Bad = Bad;"),
    case("alias, cycle", "type A = B;\ntype B = A;"),
    case("alias, generic without argument", "type G<T> = T;\ntype Bad = G;"),
    case("alias, parameter of another", "type G<T> = T;\ntype Bad = T;"),
    case("alias, unknown argument", "type G<T> = Int;\ntype Bad = G<Ghost>;"),
    case("alias, function type", "type F = fn(Int) -> Int;"),
    case("alias, text", "type F = String;"),
    case("alias, text, declared", "type String = Int;\ntype F = String;"),
    *(case(f"alias, {t}", f"type F = {t};")
      for t in ("Char", "Rational", "f64", "u8", "Nat", "0..=1", "1..=0", "Map<Int, Bool>")),
    case("alias, text in a tuple", "type F = (String, Char);"),
    case("alias, text, used", "type F = String;\nfn dead(x: F) -> F { x }"),
    case("alias, range of a constant", "const C: Int = 1;\ntype F = 0..=C;"),
    case("alias, range of a function", "fn f() -> Int { 1 }\ntype F = 0..=f();"),
    case("alias, result", "type F = Result<Int, Bool>;"),
    case("alias, generic struct", "struct Box<T> { x: T }\ntype F = Box<Int>;"),
    case("alias, generic variant", "type Box<T> = | Full(T) | Empty;\ntype F = Box<Int>;"),
    case("alias, generic struct without argument", "struct Box<T> { x: T }\ntype Bad = Box;"),
    case("alias, formula", "type F = Temporal;"),
    case("alias, effect", "trait Net { fn send(&self, x: Int) -> Self; }\ntype F = any Net;"),
    case("alias, unknown effect", "type F = any Net;"),
    case("alias, imported", "use aliaslib;"),
    case("struct, unknown", "struct Bad { x: Ghost }"),
    case("struct, Self", "struct Bad { x: Self }"),
    case("struct, generic", "struct Bad<T> { x: Ghost }"),
    case("variant, unknown", "type Bad = | A(Ghost);"),
    case("variant, generic", "type Bad<T> = | A(Ghost) | B(T);"),
    # `self` and `Self` outside an impl.
    case("self, parameter", "fn dead(self) -> Int { 1 }"),
    case("self, type", "fn dead(x: Self) -> Int { 1 }"),
    case("self, result", "fn dead(x: Int) -> Option<Self> { None }"),
    case("self, let", "fn dead() -> Int { let x: Option<Self> = None; 1 }"),
    case("self, let in a branch", "fn dead(b: Bool) -> Int { if b { let x: Option<Self> = None; 1 } else { 2 } }"),
    case("self, value", "fn dead() -> Int { self.n }"),
    case("self, spec", "spec fn dead(self) -> Int { 1 }"),
    case("self, action", "action dead(self) -> S { S { n: 0 } }"),
    case("self, generic", "fn dead<T>(self, x: T) -> Int { 1 }"),
    case("self, type, generic", "fn dead<T>(x: Self, y: T) -> Int { 1 }"),
    case("self, constant", "const C: Option<Self> = None;"),
    case("self, imported", "use selflib;"),
    case("self, method", more="    fn dead(self, x: Self) -> Self { x }\n"),
    # Type parameters of an action.
    case("generic action", "action dead<T>(x: T) -> S { S { n: 0 } }"),
    case("generic action, method", more="    action dead<T>(self, x: T) -> S { self }\n"),
    case("generic action, generic impl", "struct Box<T> { x: T }\nimpl<T> Box<T> { action dead(self) -> Box<T> { self } }"),
    case("generic action, imported", "use actlib;"),
    case("generic method", more="    fn dead<T>(self, x: T) -> T { x }\n"),
    case("generic function", "fn dead<T>(x: T) -> T { x }"),
    # Bodies that nothing reaches.
    case("body, function", "fn dead() -> Int { true }"),
    case("body, spec function", "spec fn dead() -> Int { true }"),
    case("body, method", more="    fn dead(self) -> Int { true }\n"),
    case("body, action", more="    action dead(self) -> S { true }\n"),
    case("body, free action", "action dead() -> S { true }"),
    case("body, generic function", "fn dead<T>(x: T) -> Int { true }"),
    case("body, unknown name", "fn dead() -> Int { ghost }"),
    case("body, unknown function", "fn dead() -> Int { ghost() }"),
    case("body, unknown method", "fn dead() -> Int { 1.ghost() }"),
    case("body, unknown field", more="    fn dead(self) -> Int { self.ghost }\n"),
    case("body, argument count", "fn id(x: Int) -> Int { x }\nfn dead() -> Int { id() }"),
    case("body, argument type", "fn id(x: Int) -> Int { x }\nfn dead() -> Int { id(true) }"),
    case("body, missing arm", "fn dead(x: Option<Int>) -> Int { match x { None => 0 } }"),
    case("body, repeated parameter", "fn dead(x: Int, x: Int) -> Int { x }"),
    case("body, parameter type", "fn dead(x: Ghost) -> Int { 1 }"),
    case("body, two dead ones", "fn a() -> Int { b() }\nfn b() -> Int { true }"),
    case("body, derived field", "struct T { n: Int, two: Int = true }"),
    case("body, scalar method", "impl Int { fn dead(self) -> Int { true } }"),
    case("body, generic impl", "struct Box<T> { x: T }\nimpl<T> Box<T> { fn dead(self) -> Int { true } }"),
    case("body, constant", "const C: Int = true;"),
    case("body, constant's call", "fn f() -> Int { true }\nconst C: Int = f();"),
    case("body, unset constant", "const C: Int;\nfn dead() -> Int { C }"),
    case("body, constant function", "const F: fn(Int) -> Int = fn(x: Int) { true };"),
    case("body, imported", "use badlib;"),
    case("body, formula", more="    fn live() -> Temporal { eventually(1) }\n"),
    case("formula", more="    fn live() -> Temporal { eventually(S::ok) }\n"),
    case("formula, fairness", more="    fn fair() -> Fairness { weakly_fair(S::next) }\n"),
    case("formula, unknown", more="    fn live() -> Temporal { eventually(S::ghost) }\n"),
    case("good function", "fn dead(x: Int) -> Int { x + 1 }"),
    case("good recursion", "fn dead(x: Int) -> Int { if x <= 0 { 0 } else { dead(x - 1) } }"),
    case("good action", more="    action dead(self) -> S { any x in {1, 2} { S { n: x } } }\n"),
    case("good enabled", more="    fn dead(self) -> Bool { enabled(S::next(self)) }\n"),
    case("good closure", "fn dead(f: fn(Int) -> Int) -> Int { f(1) }"),
    case("good callback", "fn dead(xs: Set<Int>) -> Bool { xs.all(fn(x) { x > 0 }) }"),
    case("good text", 'fn dead() -> String { "a" }'),
    case("good float", "fn dead(x: f64) -> f64 { x + x }"),
    case("good shifts", "fn dead(x: u8) -> u8 { x & 3 }"),
    case("good within", more="    fn dead(self) -> Temporal { always(S::ok) }\n"),
    case("good generic call", "fn id<T>(x: T) -> T { x }\nfn dead() -> Int { id(1) }"),
    case("good try", "fn dead(x: Option<Int>) -> Option<Int> { let y = x?; Some(y + 1) }"),
    case("good maps", "fn dead(x: Map<Int, Int>) -> Map<Int, Int> { x.update(1, 2) }"),
    case("good test", after="test t { model = m; }"),
    case("try in a condition", "fn dead(o: Option<Int>) -> Option<Int> { if o? == 1 { o } else { None } }"),
    case("try in a condition, no Bool", "fn dead(o: Option<Int>) -> Option<Int> { if o? { o } else { None } }"),
    case("try in a condition, result", "fn dead(o: Option<Int>) -> Int { if o? == 1 { 1 } else { 2 } }"),
    case("try in a condition, arm", "fn dead(o: Option<Int>) -> Option<Int> { if o? == 1 { true } else { None } }"),
    case("empty range", "type Gap = 0..0;\n", more="    action dead(self) -> S { any k: Gap { S { n: k } } }\n"),
    case("empty range, body", "type Gap = 0..0;\n", more="    action dead(self) -> S { any k: Gap { S { n: true } } }\n"),
    case("empty range, no Bool", "type Gap = 0..0;\n",
         more="    action dead(self) -> S { any k: Gap { S { n: if k { 1 } else { 2 } } } }\n"),
    # Two empty ranges are two types, in a result and in a closure.
    case("empty range, result", "type Gap = 0..0;\nfn dead(r: Result<Gap, Int>) -> Result<0..=0, Int> { r }"),
    case("empty range, two results", "type A = 0..0;\ntype B = 0..(-1);\nfn dead(r: Result<A, Int>) -> Result<B, Int> { r }"),
    case("empty range, if", "type Gap = 0..0;\n"
         "fn dead(b: Bool, r1: Result<Gap, Int>, r2: Result<0..=0, Int>) -> Bool { let r = if b { r1 } else { r2 }; true }"),
    case("empty range, closure", "type Gap = 0..0;\nfn dead() -> fn(Gap) -> Int { fn(x: 0..=0) { x } }"),
    case("empty range, from five", "type Gap = 5..0;\nfn dead(r: Result<Gap, Int>) -> Result<5..=5, Int> { r }"),
    # Functions that take or return one.
    case("takes a function, body", "fn dead(f: fn(Int) -> Int) -> Int { true }"),
    case("takes a function, call", "fn dead(f: fn(Int) -> Int) -> Int { f(true) }"),
    case("takes a function, result", "fn dead(f: fn(Int) -> Bool) -> Int { f(1) }"),
    case("takes a function, argument count", "fn dead(f: fn(Int) -> Int) -> Int { f(1, 2) }"),
    case("takes a function, unknown type", "fn dead(f: fn(Ghost) -> Int) -> Int { 1 }"),
    case("takes a function, unknown name", "fn dead(f: fn(Int) -> Int) -> Int { ghost }"),
    case("takes a function, two of a name", "fn dead(f: fn(Int) -> Int, f: fn(Int) -> Int) -> Int { 1 }"),
    case("takes a function, one of its name", "fn f(x: Bool) -> Bool { x }\nfn dead(f: fn(Int) -> Int) -> Bool { f(true) }"),
    case("takes a function, one of its name, good", "fn f(x: Bool) -> Bool { x }\nfn dead(f: fn(Int) -> Int) -> Int { f(1) }"),
    case("takes a function, callback", "fn dead(f: fn(Int) -> Bool) -> Bool { {1}.all(f) }"),
    case("takes a function, callback of another type", "fn dead(f: fn(Bool) -> Bool) -> Bool { {1}.all(f) }"),
    case("takes a function, method", more="    fn dead(self, f: fn(Int) -> Int) -> Int { true }\n"),
    case("takes a function, method, good", more="    fn dead(self, f: fn(Int) -> Int) -> Int { f(self.n) }\n"),
    case("takes a function, action", more="    action dead(self, f: fn(Int) -> Int) -> S { S { n: f(true) } }\n"),
    case("takes a function, spec", "spec fn dead(f: fn(Int) -> Int) -> Int { true }"),
    case("takes a function, alias", "type F = fn(Int) -> Int;\nfn dead(f: F) -> Int { true }"),
    case("takes a function, option", "fn dead(f: Option<fn(Int) -> Int>) -> Int { true }"),
    case("takes a function, calls itself", "fn dead(f: fn(Int) -> Int) -> Int { dead(f) }"),
    # Nothing else answers to the name of a parameter that holds a function.
    case("takes a function, a constant of its name",
         "const f: Int = 1;\nfn dead(f: fn(Int) -> Int) -> Int { f + 1 }"),
    case("takes a function, a constructor of its name", "type E = | A | B;\nfn dead(A: fn(Int) -> Int) -> E { A }"),
    case("takes a function, an atom of its name", "type P;\nfn dead(a: fn(Int) -> Int) -> P { a }",
         entries="type P = {a, b}; "),
    case("takes a function, a local of its name, called", "fn dead(f: fn(Int) -> Int) -> Int { let f = 1; f(2) }"),
    case("takes a function, a pattern of its name, called",
         "fn dead(f: fn(Int) -> Int) -> Int { let (f, _) = (1, 2); f(2) }"),
    case("takes a function, a local of its name, read", "fn dead(f: fn(Int) -> Int) -> Int { let f = 1; f + 1 }"),
    case("takes a function, dead caller", "fn a(f: fn(Int) -> Int) -> Int { true }\nfn b() -> Int { a(fn(x) { x }) }"),
    case("takes a function, dead caller, good", "fn a(f: fn(Int) -> Int) -> Int { f(1) }\nfn b() -> Int { a(fn(x) { x }) }"),
    case("takes a function, called", "fn ap(f: fn(Int) -> Int) -> Int { f(1) }", ok="ap(fn(x) { x }) == 1"),
    case("takes a function, called, other branch", "fn ap(f: fn(Int) -> Int, b: Bool) -> Int { if b { f(1) } else { ghost } }",
         ok="ap(fn(x) { x }, true) == 1"),
    case("returns a function, body", "fn dead() -> fn(Int) -> Int { fn(x: Int) { true } }"),
    case("returns a function, no function", "fn dead() -> fn(Int) -> Int { 1 }"),
    case("returns a function, parameter", "fn dead() -> fn(Int) -> Int { fn(x: Bool) { 1 } }"),
    case("returns a function, two parameters", "fn dead() -> fn(Int) -> Int { fn(x: Int, y: Int) { 1 } }"),
    case("returns a function, result", "fn dead() -> fn(Int) -> Int { fn(x: Int) -> Bool { true } }"),
    case("returns a function, unknown name", "fn dead() -> fn(Int) -> Int { fn(x: Int) { x + ghost } }"),
    case("returns a function, try before it",
         "fn dead(o: Option<Int>) -> fn(Int) -> Option<Int> { let a = o?; fn(x: Int) { Some(a) } }"),
    # The closure that an action returns is a function, and takes no step.
    case("returns a function, action, any",
         "action dead() -> fn(Int) -> Int { fn(x: Int) { any { 1, 2 } } }"),
    case("returns a function, action, require",
         "action dead() -> fn(Int) -> Int { fn(x: Int) { require x > 0; x } }"),
    case("returns a function, action, calls an action",
         "action helper(x: Int) -> Int { any { x, x + 1 } }\n"
         "action dead() -> fn(Int) -> Int { fn(x: Int) { helper(x) } }"),
    case("returns a function, action, good", "action dead() -> fn(Int) -> Int { fn(x: Int) { x } }"),
    case("returns a function, good", "fn dead(n: Int) -> fn(Int) -> Int { let m = n + 1; fn(x: Int) { x + m } }"),
    case("returns a function, called", "fn add(n: Int) -> fn(Int) -> Int { fn(x: Int) { x + n } }",
         ok="let f = add(self.n); f(0) == 0"),
    # Entries of a model.
    case("entry, atoms", "type P;", entries="type P = {a, b}; "),
    case("entry, atoms of a pure trait", "trait Lift { fn lift(self) -> Int; }", entries="type Lift = {a, b}; "),
    case("entry, atoms of nothing", entries="type P = {a, b}; "),
    case("entry, atoms of a struct", "struct T { x: Int }", entries="type T = {a, b}; "),
    case("entry, atoms of a variant", "type V = | A | B;", entries="type V = {a, b}; "),
    case("entry, atoms of an alias", "type A = Int;", entries="type A = {a, b}; "),
    case("entry, atoms of a generic alias", "type A<T> = Int;", entries="type A = {a, b}; "),
    case("entry, atoms of Int", entries="type Int = {a, b}; "),
    case("entry, atoms twice", "type P;", entries="type P = {a, b}; type P = {a, b}; "),
    case("entry, atoms of an effect", "trait Net { fn send(&self, x: Int) -> Self; }", entries="type Net = {a, b}; "),
    case("entry, type of nothing", entries="type P = Int; "),
    case("entry, type of an abstract type", "type P;", entries="type P = Int; "),
    case("entry, type of a struct", "struct T { x: Int }", entries="type T = Int; "),
    case("entry, constant", "const C: Int;", entries="const C = 1; "),
    case("entry, constant of nothing", entries="const C = 1; "),
    case("entry, constant with a value", "const C: Int = 1;", entries="const C = 1; "),
    case("entry, constant twice", "const C: Int;", entries="const C = 1; const C = 1; "),
    case("entry, unknown setting", entries="ghost = 1; "),
    case("entry, setting twice", entries="deadlock = true; deadlock = true; "),
    case("entry, other model, atoms", after="model other { type P = {a, b}; init = S::init; next = S::next; }"),
    case("entry, other model, constant", after="model other { const C = 1; init = S::init; next = S::next; }"),
    case("entry, other model, init", after="model other { init = S::ghost; next = S::next; }"),
    case("entry, missing atoms", "type P;"),
    case("entry, missing constant", "const C: Int;"),
    # Traits that are none, and what stands beside a copy of a generic function.
    case("trait impl, unknown", "impl Ghost for S { fn f(self) -> Int { 1 } }"),
    case("trait impl, unknown for Int", "impl Ghost for Int { fn f(self) -> Int { 1 } }"),
    case("trait impl, unknown and empty", "impl Ghost for S { }"),
    case("trait impl, unknown with arguments", "impl Ghost<Int> for S { fn f(self) -> Int { 1 } }"),
    case("trait impl, unknown and generic", "struct Box<T> { x: T }\nimpl<T> Ghost for Box<T> { fn f(self) -> Int { 1 } }"),
    case("trait impl, unknown beside a trait",
         "trait Lift { fn lift(self) -> Int; }\nimpl Ghost for S { fn f(self) -> Int { 1 } }"),
    case("trait impl, a type", "impl S for Int { fn f(self) -> Int { 1 } }"),
    case("trait impl, bound", "impl<T: Ghost> Int { fn f(self) -> Int { 1 } }"),
    case("trait impl, unknown with a dead generic", "fn id<T>(x: T) -> T { x }\nimpl Ghost for S { fn f(self) -> Int { 1 } }",
         ok="id(self.n) == 0"),
    case("trait impl, bound with a dead generic", "fn id<T>(x: T) -> T { x }\nimpl<T: Ghost> Int { fn f(self) -> Int { 1 } }",
         ok="id(self.n) == 0"),
    case("trait impl, bound of an effect",
         "trait Net { fn send(&self, x: Int) -> Self; }\nimpl<T: Net> Int { fn f(self) -> Int { 1 } }"),
    case("trait impl, trait of an import", "use traitlib;\nimpl Lift for S { fn lift(self) -> Int { 1 } }"),
    case("body, beside a generic call", "fn id<T>(x: T) -> T { x }\nfn dead() -> Int { id(true) }", ok="id(self.n) == 0"),
    case("good generic call beside another", "fn id<T>(x: T) -> T { x }\nfn dead() -> Bool { id(true) }", ok="id(self.n) == 0"),
    case("generic struct in a dead function", "struct Box<T> { x: T }\nfn dead(b: Box<Int>) -> Int { b.x }"),
    case("generic variant in a dead function", "type Box<T> = | Full(T) | Empty;\nfn dead() -> Box<Int> { Full(1) }"),
    case("trait impl, bound of a generic", "struct Box<T> { x: T }\nimpl<T: Ghost> Box<T> { fn f(self) -> Int { 1 } }"),
    case("trait impl, imported", "use impllib;"),
    case("trait impl, effect", "trait Net { fn send(&self, x: Int) -> Self; }\nstruct Q { n: Int }\n"
                               "impl Net for Q { fn send(&self, x: Int) -> Q { Q { n: x } } }"),
    case("effect, parameter", NET + "fn dead(x: any Net) -> Int { 0 }", entries="type Net = Q; "),
    case("effect, parameter of no trait", NET + "fn dead(x: any Ghost) -> Int { 0 }", entries="type Net = Q; "),
    case("effect, parameter, body", NET + "fn dead(x: any Net) -> Int { true }", entries="type Net = Q; "),
    case("trait impl, pure", "trait Lift { fn lift(self) -> Int; }\nimpl Lift for S { fn lift(self) -> Int { 1 } }"),
    case("trait, unknown type", "trait Lift { fn lift(self, x: Ghost) -> Int; }"),
    case("effect, unknown type", "trait Net { fn send(&self, x: Ghost) -> Self; }"),
    case("test, unknown model", after="test t { model = ghost; }"),
    case("test, unknown setting", after="test t { model = m; ghost = 1; }"),
    case("use, unused constant", "use goodlib;"),
    case("two functions of a name", "fn dead() -> Int { 1 }\nfn dead() -> Int { 1 }"),
    case("two types of a name", "type A = Int;\ntype A = Int;"),
]
LIBRARIES = {
    "aliaslib.spock": "type Bad = Ghost;\n",
    "selflib.spock": "fn dead(self) -> Int { 1 }\n",
    "actlib.spock": "struct T { n: Int }\naction dead<A>(x: A) -> T { T { n: 0 } }\n",
    "badlib.spock": "fn dead() -> Int { true }\n",
    "impllib.spock": "struct T { n: Int }\nimpl Ghost for T { fn f(self) -> Int { 1 } }\n",
    "traitlib.spock": "trait Lift { fn lift(self) -> Int; }\n",
    "goodlib.spock": "const C: Int = 1;\nfn dead(x: Int) -> Int { x + C }\n",
}

# Sources that Spock takes and the reader does not. No verdict, so none is wrong.
REFUSED = {"alias, text, declared", "alias, effect", "effect, parameter", "trait impl, effect",
           "takes a function, calls itself", "body, unset constant", "entry, missing atoms", "entry, missing constant",
           "empty range", "returns a function, action, good", "generic action, generic impl"}
VERDICTS = {"ok": "verified-full", "invariant": "refuted", "error": "unverified"}


def readings(exercise: Exercise, place: int, case: tuple[str, str, str]) -> tuple[str, str, dict]:
    name, source, model = case
    file = f"unused{place}.spock"
    exercise.place(file, source)
    outcome = exercise.engine_outcome(file, model)
    read = exercise.finite(dict(graph=exercise.graph(file, exercise.home), model=model, consent=True, limit=10000))
    return name, outcome["kind"], read


def unused_declarations(exercise: Exercise) -> None:
    for file, source in LIBRARIES.items():
        exercise.place(file, source)
    with ThreadPoolExecutor(limited(4)) as pool:
        rows = list(pool.map(lambda case: readings(exercise, *case), enumerate(CASES)))
    wrong = []
    for name, kind, read in rows:
        want = "unverified" if name in REFUSED else VERDICTS[kind]
        # Concrete generic data are supported, but generic receivers only allow functions.
        if name == "generic action, generic impl":
            assert kind == "ok" and read.get("reason") == "unsupported source: gap: generic data", read
        # A refusal is the reader's own, not a failure of the run.
        if read["status"] != want or want == "unverified" and not read["reason"].startswith("unsupported source: "):
            wrong.append((name, kind, read["status"], read.get("reason")))
    assert not wrong, "\n".join(map(str, [f"{len(wrong)} of {len(rows)}", *wrong]))
    # Without this, an engine that rejects everything would agree with a reader that does.
    kinds = Counter(kind for _, kind, _ in rows)
    assert kinds == {"ok": 68, "error": 140, "proved": 4}, kinds
