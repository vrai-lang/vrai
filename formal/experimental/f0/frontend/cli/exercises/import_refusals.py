"""An import never changes what a name of the entry means without a refusal.

A linker gives the declarations of another file new names. Where Spock goes by the declared name, by the type of the
matched value or by what a local holds, the new name could reach another declaration, or make a pattern a variable
that takes every value. The reader refuses those sources. Each predicate is true in ordinary Spock, and each source
runs through the three linkers. READ has valid sources of nearly the same form, which are still proved.
"""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import ROUTES, Case, Comparison, entry

if TYPE_CHECKING:
    from exercise import Exercise

LETTER = "type Letter = | low | high\n"
COLOR = "type Color = | Red | Blue\n"
AT = "fn at(n: Int) -> Bool { let low = 99; match n { low => low == 1 } }\n"
COUNTED = "type Other = | X | Y\nimpl Other { fn count() -> Int { { v for v: Self }.len() } }\n"
CALLED = "fn g(x: Int) -> Int { 1 }\nfn h(g: Int) -> Int { g(g) }\n"
OWN = "fn g(x: Int) -> Int { 2 }\n"
HUE = """type Color = | Red(Int) | Blue
type Hue = Color;
impl Color { fn Red(n: Int) -> Bool { true } }
fn alike() -> Bool { Hue::Red(1) == Hue::Red(2) }
"""
FAILS = "fn f(x: Int) -> Result<Int, Int> { Err(x) }\n"
GHOST = """struct Pair { #g: Int, n: Int }
fn first(p: Pair) -> Int { let Pair { #g, n } = p; g + n }
"""

REFUSED: dict[str, Case] = {
    # A bare name in an arm on an integer is a new variable, also if an imported variant has a constructor of that name.
    "arm": ({"lib": LETTER}, "use lib::*;\n" + AT, ["at(1)", "!at(2)"]),
    "arm_selected": ({"lib": LETTER}, "use lib::{Letter, low};\n" + AT, ["at(1)", "!at(2)"]),
    "arm_in_module": ({"lib": LETTER + AT}, "use lib;\n", ["lib::at(1)", "!lib::at(2)"]),
    "arm_tuple": ({"lib": LETTER}, """use lib::*;
fn at(n: Int) -> Bool { let low = 99; match (n, 2) { (low, _) => low == 1 } }
""", ["at(1)", "!at(2)"]),
    "arm_uppercase": ({"a": COLOR}, """use a::*;
fn at(n: Int) -> Bool { let Red = 99; match n { Red => Red == 1 } }
""", ["at(1)", "!at(2)"]),
    "arm_parameter": ({"a": COLOR}, """use a::*;
fn at(Red: Int, n: Int) -> Bool { match n { Red => Red == 1 } }
""", ["at(99, 1)", "!at(1, 2)"]),
    # Spock takes a renamed import back to its declared name before it looks for a constructor.
    "renamed_swap": ({"a": COLOR}, """use a::{Color, Red as Blue};
fn held() -> Color { Blue }
fn arm(c: Color) -> Bool { match c { Blue => true, _ => false } }
""", ["held() == Color::Red", "arm(Color::Red)", "!arm(Color::Blue)"]),
    "renamed_lowercase": ({"a": COLOR}, """use a::{Color, Red as red, Blue};
fn arm(c: Color) -> Bool { match c { red => true, _ => false } }
""", ["arm(Color::Red)", "!arm(Color::Blue)"]),
    "renamed_field": ({"a": COLOR}, """use a::{Color, Red as red};
struct Kept { red: Color }
fn arm(k: Kept) -> Bool { match k { Kept { red } => true, _ => false } }
""", ["arm(Kept { red: Color::Red })", "!arm(Kept { red: Color::Blue })"]),
    "renamed_function": ({"m": "fn low() -> Bool { true }\n", "lib": LETTER}, """use m::{low as other};
use lib::{Letter};
fn arm(c: Letter) -> Bool { match c { other => true, _ => false } }
""", ["arm(Letter::low)", "!arm(Letter::high)"]),
    "renamed_to_upper": ({"a": "type foo = Int;\n", "c": COLOR}, """use a::{foo as Red};
use c::{Color};
fn arm(x: Color) -> Bool { match x { Red => true, _ => false } }
""", ["arm(Color::Red)", "arm(Color::Blue)"]),
    "renamed_to_lower": ({"a": "type foo = Int;\n", "c": LETTER}, """use a::{foo as low};
use c::{Letter};
fn arm(x: Letter) -> Bool { match x { low => true, _ => false } }
""", ["arm(Letter::low)", "arm(Letter::high)"]),
    "renamed_from_none": ({"a": "type None = Int;\n"}, """use a::{None as other};
fn arm(o: Option<Int>) -> Bool { match o { other => true, _ => false } }
""", ["!arm(Some(1))"]),
    "renamed_result": ({"lib": FAILS}, """use lib::{f as Ok};
fn test() -> Bool { let Ok = 1 + 1; let r: Result<Int, Int> = Ok(Ok); r.is_ok() }
""", ["!test()"]),
    # A shorthand ghost field `#low` beside a selectively imported variant with constructor `low`.
    "ghost_ctor_match": ({"lib": LETTER}, """use lib::{Letter};
struct Pair { #low: Letter, n: Int }
fn arm(p: Pair) -> Bool { match p { Pair { #low, n } => n == 1, _ => false } }
""", ["arm(Pair { #low: Letter::low, n: 1 })", "!arm(Pair { #low: Letter::high, n: 1 })"]),
    "ghost_ctor_guarded": ({"lib": LETTER}, """use lib::{Letter};
struct Pair { #low: Letter, n: Int }
fn arm(p: Pair) -> Bool { match p { Pair { #low, n } if n == 1 => true, _ => false } }
""", ["arm(Pair { #low: Letter::low, n: 1 })", "!arm(Pair { #low: Letter::high, n: 1 })"]),
    # A field without a pattern is a pattern of that name.
    "field": ({"lib": LETTER + "type Box = | Full { low: Letter }\n"}, """use lib::*;
fn arm(b: Box) -> Bool { match b { Full { low } => true, _ => false } }
""", ["arm(Box::Full { low: Letter::low })", "!arm(Box::Full { low: Letter::high })"]),
    # A type that a file imports as `Self` is that type, also inside an `impl`.
    "self_renamed": ({"lib": "type Door = | A | B | C\n"}, "use lib::{Door as Self};\n" + COUNTED, ["Other::count() == 3"]),
    "self_glob": ({"lib": "type Self = | A | B | C\n"}, "use lib::*;\n" + COUNTED, ["Other::count() == 3"]),
    # An alias has the constructors of its type and not the functions.
    "alias_member": ({"a": COLOR}, "use a;\n" + HUE, ["!alike()"]),
    # A local that holds no function does not hide the function of its name.
    "callee": ({"lib": CALLED}, "use lib;\n" + OWN, ["lib::h(5) == 1"]),
    "callee_let": ({"lib": "fn g(x: Int) -> Int { 1 }\nfn k() -> Int { let g = 1 + 1; g(g) }\n"}, "use lib;\n" + OWN,
                   ["lib::k() == 1"]),
    "callee_generic": ({"lib": "fn g<T>(x: T) -> Int { 1 }\nfn h(g: Int) -> Int { g::<Int>(g) }\n"},
                       "use lib;\nfn g<T>(x: T) -> Int { 2 }\n", ["lib::h(5) == 1"]),
}
# Cases where one linker had a wrong verdict while another already reads the source soundly.
PAYLOAD: Case = ({"lib": LETTER}, """use lib::*;
fn arm(o: Option<Letter>) -> Bool { match o { Some(low) => true, _ => false } }
""", ["arm(Some(Letter::low))", "!arm(Some(Letter::high))"])
GHOST_REFUSED: Case = ({"lib": "const g: Int = 99;\n"}, "use lib::*;\n" + GHOST, ["first(Pair { #g: 1, n: 2 }) == 3"])
GHOST_SHADOW = """struct Pair { #g: Int, n: Int }
fn first(p: Pair) -> Int { let g = 99; let Pair { #g, n } = p; g + n }
"""
READ: dict[str, Case] = {
    "arm": ({"lib": LETTER}, """use lib::*;
fn at(n: Int) -> Bool { let m = 99; match n { m => m == 1 } }
""", ["at(1)", "!at(2)"]),
    "arm_constructor": ({"lib": LETTER}, """use lib::*;
fn is_low(c: Letter) -> Bool { match c { low => true, high => false } }
""", ["is_low(Letter::low)", "!is_low(Letter::high)"]),
    "renamed": ({"m": "fn plus(n: Int) -> Int { n + 1 }\nconst LIMIT: Int = 3;\n", "a": COLOR}, """use m::{plus as bump, LIMIT as bound};
use a::{Color as Paint, Red, Blue};
fn arm(c: Paint) -> Bool { match c { Red => true, Blue => false } }
""", ["bump(1) == 2", "bound == 3", "arm(Paint::Red)", "!arm(Paint::Blue)"]),
    "field": ({"lib": LETTER + "type Box = | Full { held: Letter }\n"}, """use lib::*;
fn arm(b: Box) -> Bool { match b { Full { held } => held == Letter::low } }
""", ["arm(Box::Full { held: Letter::low })", "!arm(Box::Full { held: Letter::high })"]),
    "payload": ({"lib": LETTER}, """use lib::*;
fn arm(o: Option<Letter>) -> Bool { match o { Some(v) => v == Letter::low, None => false } }
""", ["arm(Some(Letter::low))", "!arm(Some(Letter::high))"]),
    "self": ({"lib": "type Door = | A | B | C\n"}, "use lib::{Door};\n" + COUNTED, ["Other::count() == 2"]),
    "alias_member": ({"a": COLOR}, """use a::{Color};
type Hue = Color;
fn blue(c: Color) -> Bool { match c { Hue::Blue => true, _ => false } }
""", ["blue(Hue::Blue)", "!blue(Hue::Red)"]),
    "callee": ({"lib": "fn g(x: Int) -> Int { 1 }\nfn h(n: Int) -> Int { g(n) }\n"}, "use lib;\n" + OWN,
               ["lib::h(5) == 1", "g(5) == 2"]),
    "callee_function": ({"lib": """fn g(x: Int) -> Int { 1 }
fn use_it(g: fn(Int) -> Int) -> Int { g(3) }
fn call() -> Int { use_it(fn(x) { x + 4 }) }
"""}, "use lib;\n" + OWN, ["lib::call() == 7"]),
    "ghost": ({"lib": "const other: Int = 99;\n"}, "use lib::*;\n" + GHOST_SHADOW, ["first(Pair { #g: 1, n: 2 }) == 3"]),
}
# A generic function gives a type that the linker does not see, so the elaborator refuses the arm.
RANDOM = """use lib::*;
fn id<T>(v: T) -> T { v }
struct State { ok: Bool, n: Int }
impl State {
    action init() -> State { State { ok: true, n: 1 } }
    action next(self) -> State {
        random NAME in {id(99)} { match self.n { NAME => State { ok: NAME == 1, n: self.n }, } }
    }
    fn holds(self) -> Bool { self.ok }
    fn fails(self) -> Bool { !self.ok }
}
model holds { init = State::init; next = State::next; invariants = [State::holds]; }
model fails { ..holds; invariants = [State::fails]; }
"""


def import_refusals(exercise: Exercise) -> None:
    both = Comparison(exercise, "import_refusals")
    for name, (files, before, predicates) in REFUSED.items():
        for route in ROUTES:
            source = both.place(f"refused_{name}_{route}", files, entry(before, predicates, route))
            both.expect(f"refused/{name}/{route}", source, "fails", "invariant", "unverified")
            if name in ("renamed_to_upper", "renamed_to_lower", "renamed_from_none",
                        "ghost_ctor_match", "ghost_ctor_guarded"):
                both.expect(f"refused/{name}/{route}", source, "holds", "ok", "unverified")
    for name, (files, before, predicates) in READ.items():
        for route in ROUTES:
            source = both.place(f"read_{name}_{route}", files, entry(before, predicates, route))
            both.expect(f"read/{name}/{route}", source, "holds", "ok", "verified-full")
            both.expect(f"read/{name}/{route}", source, "fails", "invariant", "refuted")
    # On pinned, ModuleWalk refuses `Some(low)` when `low` is a constructor and falls back to V11Link, which reads it.
    files, before, predicates = PAYLOAD
    for route in ROUTES:
        source = both.place(f"payload_{route}", files, entry(before, predicates, route))
        both.expect(f"payload/{route}", source, "holds", "ok", "verified-full")
        both.expect(f"payload/{route}", source, "fails", "invariant", "refuted")
    # A ghost field `#g` beside an imported `const g`: V11Link strips `#`, while V11LinkImports refuses it.
    files, before, predicates = GHOST_REFUSED
    for route, verdicts in (("pinned", ("verified-full", "refuted")), ("fallback", ("verified-full", "refuted")),
                            ("imports", ("unverified", "unverified"))):
        source = both.place(f"ghost_{route}", files, entry(before, predicates, route))
        both.expect(f"ghost/{route}", source, "holds", "ok", verdicts[0])
        both.expect(f"ghost/{route}", source, "fails", "invariant", verdicts[1])
    # Invalid sources that ordinary Spock rejects and every linker must refuse.
    spock_refused = {
        "self_outside": ({"lib": "struct Door { ok: Bool }\ntype Self = Door;\nfn mk() -> Self { Door { ok: true } }\n"},
                         "use lib;\n", ["lib::mk().ok"]),
        "renamed_to_ctor_expr": ({"a": "type foo = Int;\n", "c": COLOR},
                                 "use a::{foo as Red};\nuse c::{Color};\nfn held() -> Color { Red }\n",
                                 ["held() == Color::Red"]),
        "renamed_from_ok": ({"a": "type Ok = Int;\n"},
                            "use a::{Ok as other};\nfn arm(r: Result<Int, Int>) -> Bool { match r { other => true, _ => false } }\n",
                            ["arm(Err(1))"]),
    }
    for name, (files, before, predicates) in spock_refused.items():
        for route in ROUTES:
            source = both.place(f"{name}_{route}", files, entry(before, predicates, route))
            both.expect(f"{name}/{route}", source, "holds", "refused", "unverified")
    for kind, name, verdicts in (("refused", "low", ("unverified", "unverified")),
                                 ("read", "m", ("verified-full", "refuted"))):
        source = both.place(f"{kind}_random", {"lib": LETTER}, RANDOM.replace("NAME", name))
        both.expect(f"{kind}/random", source, "holds", "ok", verdicts[0])
        both.expect(f"{kind}/random", source, "fails", "invariant", verdicts[1])
    # Past the states that the engine explores first, so a proof would be the only answer.
    for name in ("arm", "renamed_swap", "renamed_lowercase", "renamed_to_upper", "renamed_from_none",
                 "field", "self_renamed", "alias_member", "callee"):
        files, before, predicates = REFUSED[name]
        both.late(name, files, before, "(" + " && ".join(predicates) + ")")
    both.finish()
