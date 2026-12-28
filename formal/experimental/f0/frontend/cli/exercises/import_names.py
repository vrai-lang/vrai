"""An import that renames a declaration, and a local with the name of a function, mean what Spock says they mean.

Spock takes a bare name back to its declared one before it looks for a constructor. A linker that looks for the
name as written finds another constructor, or none, and then a pattern takes every value. As in
`prelude_names`, each predicate is true in ordinary Spock and each source runs through all three linkers.
"""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import ROUTES, Case, Comparison, entry

if TYPE_CHECKING:
    from exercise import Exercise

COLOR = "type Color = | Red | Blue\n"
LETTER = "type Letter = | low | high\n"
BLUE = """fn held() -> Color { Blue }
fn typed() -> Bool { let c: Color = Blue; c == Color::Red }
fn arm(c: Color) -> Bool { match c { Blue => true, _ => false } }
"""
IS_BLUE = ["held() == Color::Red", "typed()", "arm(Color::Red)", "!arm(Color::Blue)"]
PAIR = "type Pair = | Left(Int) | Right(Int)\n"
SIDE = "type Side = | Near { n: Int } | Far { n: Int }\n"
FLAG = "type Flag = | Red | Green\n"
CALLED = """fn g(x: Int) -> Int { 1 }
fn h(g: Int) -> Int { g(g) }
"""
OWN = "use lib;\nfn g(x: Int) -> Int { 2 }\n"
HUE = "type Color = | Red(Int) | Blue\ntype Hue = Color;\nimpl Color { fn Red(n: Int) -> Bool { true } }\n"
SAME = "fn alike() -> Bool { Hue::Red(1) == Hue::Red(2) }\n"
SHORT = "type Letter = | low | high\ntype Box = | Full { low: Letter }\n"
WIDE = "fn wide() -> Int { let x: u8 = 1u8; x.to_int() }\n"
HALF = "fn val() -> Int { let r: Rational = Rational::new(1, 2); r.num() }\n"
COUNTED = "type Other = | X | Y\nimpl Other { fn count() -> Int { { x for x: Self }.len() } }\n"
FAILS = "fn f(x: Int) -> Result<Int, Int> { Err(x) }\n"


def result(before: str, made: str, parameter: str = "n") -> str:
    return f"""fn test({parameter}: Int) -> Bool {{
    {before}let r: Result<Int, Int> = {made};
    r.is_ok()
}}
"""


# The last component has a letter for each route: read, or refused.
CASES: dict[str, tuple[Case, str]] = {
    "renamed": (({"a": COLOR}, "use a::{Color, Red as Blue};\n" + BLUE, IS_BLUE), "yyy"),
    "swapped": (({"a": COLOR}, "use a::{Color, Red as Blue, Blue as Red};\n" + BLUE + """
fn other() -> Color { Red }
""", [*IS_BLUE, "other() == Color::Blue"]), "yyy"),
    "new_name": (({"a": COLOR}, """use a::{Color, Red as Green, Blue};
fn held() -> Color { Green }
fn arm(c: Color) -> Bool { match c { Green => true, Blue => false } }
""", ["held() == Color::Red", "arm(Color::Red)", "!arm(Color::Blue)"]), "yyy"),
    "beside_module": (({"a": COLOR}, "use a;\nuse a::{Red as Blue};\n" + BLUE.replace("Color", "a::Color"),
                       [p.replace("Color", "a::Color") for p in IS_BLUE]), "yyy"),
    "item_path": (({"a": COLOR}, "use a::{Color};\nuse a::Red as Blue;\n" + BLUE, IS_BLUE), "yyy"),
    "swapped_lowercase": (({"l": LETTER}, """use l::{Letter, low as high, high as low};
fn held() -> Letter { high }
fn arm(c: Letter) -> Bool { match c { high => true, _ => false } }
""", ["held() == Letter::low", "arm(Letter::low)", "!arm(Letter::high)"]), "yyy"),
    "in_module": (({"a": COLOR, "middle": "use a::{Color, Red as Blue};\n" + BLUE}, "use middle;\nuse a::{Color};\n",
                   ["middle::held() == Color::Red", "middle::typed()", "!middle::arm(Color::Blue)"]), "yyy"),
    "lowercase": (({"a": COLOR}, """use a::{Color, Red as red, Blue};
fn held() -> Color { red }
fn arm(c: Color) -> Bool { match c { red => true, _ => false } }
""", ["held() == Color::Red", "arm(Color::Red)", "!arm(Color::Blue)"]), "yyy"),
    "payload": (({"p": PAIR}, """use p::{Pair, Left as Right};
fn made() -> Pair { Right(1) }
fn got(p: Pair) -> Int { match p { Right(n) => n, _ => 0 } }
""", ["made() == Pair::Left(1)", "got(Pair::Left(3)) == 3", "got(Pair::Right(3)) == 0"]), "yyy"),
    "record": (({"s": SIDE}, """use s::{Side, Near as Far};
fn made() -> Side { Far { n: 1 } }
fn got(s: Side) -> Int { match s { Far { n } => n, _ => 0 } }
""", ["made() == Side::Near { n: 1 }", "got(Side::Near { n: 3 }) == 3", "got(Side::Far { n: 3 }) == 0"]), "yyy"),
    # The expected type has a constructor with the declared name, so it is that one.
    "other_type": (({"a": COLOR, "f": FLAG}, """use a::{Color, Red as Stop};
use f::{Flag};
fn flag() -> Flag { Stop }
fn color() -> Color { Stop }
""", ["flag() == Flag::Red", "color() == Color::Red"]), "yyn"),
    # A field without a pattern is a pattern of that name.
    "short_struct": (({"a": COLOR}, """use a::{Color, Red as red};
struct Kept { red: Color }
fn arm(k: Kept) -> Bool { match k { Kept { red } => true, _ => false } }
""", ["arm(Kept { red: Color::Red })", "!arm(Kept { red: Color::Blue })"]), "nnn"),
    "short_variant": (({"l": SHORT}, """use l::*;
fn arm(x: Box) -> Bool { match x { Full { low } => true, _ => false } }
""", ["arm(Box::Full { low: Letter::low })", "!arm(Box::Full { low: Letter::high })"]), "nnn"),
    # The declared name of a function is a constructor of the matched type.
    "function_alias": (({"m": "fn low() -> Bool { true }\n", "l": LETTER}, """use m::{low as other};
use l::{Letter};
fn arm(c: Letter) -> Bool { match c { other => true, _ => false } }
""", ["arm(Letter::low)", "!arm(Letter::high)"]), "nnn"),
    "option_from": (({"r": "type Reply = | Some(Int) | None\n"}, """use r::{Reply, None as Nothing};
fn held() -> Reply { Nothing }
""", ["held() == Reply::None"]), "nnn"),
    "option_to": (({"a": COLOR}, """use a::{Color, Red as None};
fn held() -> Color { None }
""", ["held() == Color::Red"]), "nnn"),
    # The constructor and the function of an imported file keep different names.
    "alias_in_module": (({"a": HUE + SAME + "fn made() -> Bool { Color::Red(1) }\n"}, "use a;\n",
                         ["!a::alike()", "a::made()", "a::Hue::Red(1) != a::Hue::Red(2)"]), "yyy"),
    "alias_same_file": (({"a": COLOR}, "use a;\n" + HUE + SAME, ["!alike()"]), "nnn"),
    # No pattern is a function. Two linkers read no pattern through an alias if it has a payload.
    "alias_pattern": (({"a": COLOR}, "use a;\n" + HUE + """fn got(c: Color) -> Int {
    match c { Hue::Red(n) => n, _ => 0 }
}
fn made() -> Bool { Color::Red(1) }
""", ["got(Hue::Blue) == 0", "made()"]), "nny"),
    "alias_plain": (({"a": COLOR}, """use a::{Color};
type Hue = Color;
fn blue(c: Color) -> Bool { match c { Hue::Blue => true, _ => false } }
""", ["Hue::Blue == Color::Blue", "blue(Hue::Blue)", "!blue(Hue::Red)"]), "yyy"),
    # A local that is no function does not hide the callee. The third linker knows no types of locals.
    "callee": (({"lib": CALLED}, OWN + "fn h(g: Int) -> Int { g(g) }\n", ["lib::h(5) == 1", "h(5) == 2"]), "yyn"),
    # Then the argument has the type of the constructor's payload, so `Red` is not the entry's.
    "callee_constructor": (({"a": COLOR + "type Note = | One(Color) | Two\n"}, "use a::{Color, Note, One};\n" + FLAG + """
fn more(One: Int) -> Note { One(Red) }
fn same_name(One: Color) -> Note { One(One) }
""", ["more(1) == Note::One(Color::Red)", "same_name(Color::Blue) == Note::One(Color::Blue)"]), "yyn"),
    "callee_let": (({"lib": CALLED + "fn k() -> Int { let g = 1 + 1; g(g) }\n"}, OWN, ["lib::k() == 1"]), "nnn"),
    "callee_generic": (({"lib": "fn g<T>(x: T) -> Int { 1 }\nfn h(g: Int) -> Int { g::<Int>(g) }\n"}, """use lib;
fn g<T>(x: T) -> Int { 2 }
""", ["lib::h(5) == 1"]), "nnn"),
    "callee_function": (({"lib": """fn g(x: Int) -> Int { 1 }
fn use_it(g: fn(Int) -> Int) -> Int { g(3) }
fn call() -> Int { use_it(fn(x) { x + 4 }) }
"""}, OWN, ["lib::call() == 7"]), "yyy"),
    # These types are function types too, which a linker does not see in the parameter.
    "callee_alias": (({"lib": """type Step = fn(Int) -> Int;
fn g(x: Int) -> Int { 1 }
fn use_it(g: Step) -> Int { g(3) }
fn call() -> Int { use_it(fn(x) { x + 4 }) }
"""}, OWN, ["lib::call() == 7"]), "nnn"),
    "callee_given": (({"lib": """type Step;
fn g(x: Int) -> Int { 1 }
fn use_it(g: Step) -> Int { g(3) }
"""}, """use lib { type Step = fn(Int) -> Int; }
fn g(x: Int) -> Int { 2 }
fn call() -> Int { lib::use_it(fn(x) { x + 4 }) }
""", ["call() == 7"]), "nnn"),
    # An imported `Self` is that type, also inside an `impl`.
    "self_import": (({"lib": "type Door = | A | B | C\n"}, "use lib::{Door as Self};\n" + COUNTED,
                     ["Other::count() == 3"]), "nnn"),
    "self_glob": (({"lib": "type Self = | A | B | C\n"}, "use lib::*;\n" + COUNTED, ["Other::count() == 3"]), "nnn"),
    "self_import_in_module": (({"lib": "type Door = | A | B | C\n", "middle": "use lib::{Door as Self};\n" + COUNTED},
                               "use middle;\n", ["middle::Other::count() == 3"]), "nnn"),
    # A record is still of the `impl`'s type, and in front of a member the name is the imported type.
    "self_import_record": (({"lib": "type Door = | A | B | C\n"}, """use lib::{Door as Self};
struct Pane { n: Int }
impl Pane { fn mk() -> Pane { Self { n: 1 } } }
""", ["Pane::mk().n == 1"]), "nny"),
    # An imported function named like a built-in constructor comes before it, and a local that is no function hides
    # neither. Without its type a linker cannot tell what the local is.
    "ok_import": (({"lib": FAILS}, "use lib::{f as Ok};\n" + result("", "Ok(2)"), ["!test(1)"]), "yyy"),
    "ok_local": (({"lib": FAILS}, "use lib::{f as Ok};\n" + result("let Ok = 1 + 1; ", "Ok(Ok)"), ["!test(1)"]), "nnn"),
    "ok_own_name": (({"lib": FAILS.replace("fn f", "fn Ok")}, "use lib::{Ok};\n" + result("let Ok = 1 + 1; ", "Ok(Ok)"),
                     ["!test(1)"]), "nnn"),
    "ok_parameter": (({"lib": FAILS}, "use lib::{f as Ok};\n" + result("", "Ok(Ok)", "Ok"), ["!test(1)"]), "yyn"),
    "err_local": (({"lib": "fn f(x: Int) -> Result<Int, Int> { Ok(x) }\n"},
                   "use lib::{f as Err};\n" + result("let Err = 1 + 1; ", "Err(Err)"), ["test(1)"]), "nnn"),
    "ok_in_module": (({"lib": FAILS, "middle": "use lib::{f as Ok};\n" + result("let Ok = 1 + 1; ", "Ok(Ok)")},
                      "use middle;\n", ["!middle::test(1)"]), "nnn"),
    "beside_no_type": (({"lib": "fn Rational() -> Int { 1 }\n" + HALF}, "use lib;\n", ["lib::val() == 1"]), "nny"),
    "beside_entry_fn": (({"lib": HALF}, "use lib;\nfn Rational() -> Int { 1 }\n", ["lib::val() == 1"]), "nny"),
    "owner_type_position": (({"lib": WIDE}, "use lib;\ntype u8 = | Red | Blue\n", ["lib::wide() == 1"]), "yyy"),
}
OUTSIDE = "struct Door { ok: Bool }\ntype Self = Door;\n"
SELVES = {
    "record": "fn mk() -> Door { Self { ok: true } }\n",
    "annotation": "fn mk() -> Self { Door { ok: true } }\n",
    "pattern": "fn mk() -> Door { match (Door { ok: true }) { Self { ok } => Door { ok } } }\n",
    "let": "fn mk() -> Door { let Self { ok } = Door { ok: true }; Door { ok } }\n",
}
# Spock finds no member through `Self`, not even inside the `impl` that has it.
SELF_MEMBERS = {
    "function": "    fn mk() -> Bool { true }\n    fn go() -> Bool { Self::mk() }\n",
    "method": "    fn mk(self) -> Bool { self.ok }\n    fn go() -> Bool { Self::mk(Door { ok: true }) }\n",
    "callback": "    fn one(n: Int) -> Bool { n == 1 }\n    fn go() -> Bool { {1}.all(Self::one) }\n",
}
# Ordinary Spock finds no function `g` in the file of the call, and none of a type through its alias.
MISSING: dict[str, Case] = {
    "callee_missing": ({"lib": "fn h(g: Int) -> Int { g(g) }\n"}, OWN, ["lib::h(5) == 2"]),
    "alias_function": ({"a": COLOR}, """use a;
type Tint = | Dark | Light
type Shade = Tint;
impl Tint { fn made(n: Int) -> Bool { true } }
""", ["Shade::made(1)"]),
    # Outside an `impl` a `Self` that stands alone is nothing, also beside a type of that name.
    **{f"self_{shape}": ({}, OUTSIDE + made, ["mk().ok"]) for shape, made in SELVES.items()},
    **{f"self_{shape}_imported": ({"lib": OUTSIDE + made}, "use lib;\n", ["lib::mk().ok"])
       for shape, made in SELVES.items()},
    "self_import_result": ({"lib": "struct Door { n: Int }\n"}, """use lib::{Door as Self};
struct Other { n: Int }
impl Other { fn mk() -> Self { Other { n: 1 } } }
""", ["Other::mk().n == 1"]),
    "ok_pattern": ({"lib": FAILS}, """use lib::{f as Ok};
fn test(r: Result<Int, Int>) -> Bool { match r { Ok(_) => true, Err(_) => false } }
""", ["!test(Err(1))"]),
    **{f"self_member_{shape}": ({}, "struct Door { ok: Bool }\nimpl Door {\n" + made + "}\n", ["Door::go()"])
       for shape, made in SELF_MEMBERS.items()},
    **{f"self_member_{shape}_imported": ({"lib": "struct Door { ok: Bool }\nimpl Door {\n" + made + "}\n"},
                                         "use lib;\n", ["lib::Door::go()"])
       for shape, made in SELF_MEMBERS.items()},
}
# An alias has the constructors of its type and not the functions, also if both have one name.
HUES = """type Color = | Red(Int) | Blue
ALIAS
impl Color {
    fn Red(n: Int) -> Bool { true }
}
struct Door { ok: Bool }
impl Door {
    action init() -> Door { Door { ok: true } }
    action next(self) -> Door { Door { ok: MADE::Red(1) == MADE::Red(2) } }
    fn shut(self) -> Bool { self.ok }
}
model m { init = Door::init; next = Door::next; invariants = [Door::shut]; }
"""
STEP = """struct State { ok: Bool }
impl State {
    action init() -> State { State { ok: true } }
    action next(self) -> State { NEXT }
    fn ok(self) -> Bool { self.ok }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"""
HELD = """struct State { a: Answer }
impl State {
    action init() -> State { State { a: Some(1) } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { true }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"""
ANSWER = "type Answer = | Some | None\n"
PAID = "type Answer = | Some(Int) | Other\nimpl Answer {\n    fn is_some(self) -> Bool { false }\n}\n"
ASKED = STEP.replace("NEXT", "State { ok: !Some(1).is_some() }")


def loose(made: str) -> str:
    return STEP.replace("NEXT", f"let x = {made}; State {{ ok: x == {made} }}")


# Sources from the review of PR 1617: a file `replies`, the entry, what ordinary Spock says, and Lean's verdict.
REVIEWED = {
    "alias": (ANSWER, "use replies;\n" + HUES.replace("ALIAS", "type Hue = Color;").replace("MADE", "Hue"),
              "invariant", "unverified"),
    "self_alias": (ANSWER, "use replies;\n" + HUES.replace("ALIAS", "type Self = Color;").replace("MADE", "Self"),
                   "invariant", "unverified"),
    "alias_of_alias": (ANSWER, "use replies;\n" + HUES.replace("ALIAS", "type Hue = Color;\ntype Shade = Hue;")
                       .replace("MADE", "Shade"), "invariant", "unverified"),
    "some_item": (PAID, "use replies::{Answer, Some};\n" + ASKED, "invariant", "refuted"),
    "some_glob": (PAID, "use replies::*;\n" + ASKED, "invariant", "refuted"),
    "some_held": (PAID, "use replies::{Answer, Some};\n" + HELD, "refused", "unverified"),
    "renamed_some": ("type Answer = | Some(Int) | None\n", "use replies::{Answer, Some as Sure};\n" + loose("Sure(1)"),
                     "refused", "unverified"),
    "renamed_bare": (ANSWER, "use replies::{Answer, Some as Sure};\n" + loose("Sure"), "refused", "unverified"),
    "renamed_none": ("type Answer = | Some | None(Int)\n", "use replies::{Answer, None as Absent};\n"
                     + loose("Absent(1)"), "refused", "unverified"),
    "renamed_record": ("type Answer = | Some { x: Int } | None\n", "use replies::{Answer, Some as Sure};\n"
                       + loose("Sure { x: 1 }"), "refused", "unverified"),
}
# Sources from the review of PR 1633. The entry's type of that name is not in sight of the imported file.
HIJACKED = {
    f"{kind}_{ctor}_{read}": (f"""type Other = | {ctor} {{ x: Int }} | Empty
impl Other {{ fn val(self) -> Int {{ 10 }} }}
fn make() -> Int {{ let r = {ctor} {{ x: 1 }}; {used} }}
""", f"use replies;\n{declared.replace('NAME', ctor)}" + STEP.replace("NEXT", f"State {{ ok: replies::make() == {value} }}"),
                              "refused", "unverified")
    for ctor in ("Some", "None")
    for kind, declared in (("struct", "struct NAME { x: Int }\nimpl NAME { fn val(self) -> Int { self.x + 99 } }\n"),
                           ("alias", "struct Box { x: Int }\nimpl Box { fn val(self) -> Int { self.x + 99 } }\n"
                                     "type NAME = Box;\n"))
    for read, used, value in (("method", "r.val()", 100), ("field", "r.x", 1))
}
REVIEWED |= HIJACKED
REVIEWED |= {
    f"atoms_{name}": (f"fn count() -> Int {{ {{ x for x: {name} }}.len() }}\n", f"use replies;\ntype {name};\n"
                      + STEP.replace("NEXT", "State { ok: replies::count() == 2 }")
                      .replace("model m { ", f"model m {{ type {name} = {{a, b}}; "), "refused", "unverified")
    for name in ("Result", "Rational", "String", "Char", "f64")
}
# The same beside a declaration of that name in the imported file that is no type, so it hides none.
NO_TYPE = {"fn": "fn NAME() -> Int { 1 }\n", "const": "const NAME: Int = 1;\n", "ctor": "type Tag = | NAME | Other\n"}
ENTRY_TYPES = {"atoms": "type NAME;\n", "variant": "type NAME = | A | B\n", "range": "type NAME = 0..=1;\n"}
REVIEWED |= {
    f"beside_{kind}_{name}_{shape}": (
        beside.replace("NAME", name) + f"fn count() -> Int {{ {{ x for x: {name} }}.len() }}\n",
        "use replies;\n" + declared.replace("NAME", name)
        + STEP.replace("NEXT", "State { ok: replies::count() == 2 }")
        .replace("model m { ", f"model m {{ type {name} = {{a, b}}; " if shape == "atoms" else "model m { "),
        "refused", "unverified")
    for kind, beside in NO_TYPE.items()
    for name, shape in (("Result", "atoms"), ("Result", "variant"), ("Char", "range"), ("String", "atoms"),
                        ("f64", "atoms"))
    for declared in (ENTRY_TYPES[shape],)
}
REVIEWED |= {
    f"beside_{kind}_Rational": (beside.replace("NAME", "Rational") + HALF, """use replies;
struct Rational { n: Int }
impl Rational {
    fn new(a: Int, b: Int) -> Rational { Rational { n: 99 } }
    fn num(self) -> Int { self.n }
}
""" + STEP.replace("NEXT", "State { ok: replies::val() == 99 }"), "invariant", "unverified")
    for kind, beside in NO_TYPE.items()
}
# Before a member, an imported file's built-in type is not the entry's type of that name either.
OWNED = {
    "value": "fn bad() -> Bool { NAME::Red == NAME::Red }\n",
    "call": "fn bad() -> Bool { NAME::f() == 99 }\n",
    "pattern": "fn bad() -> Bool { match NAME::Red { NAME::Red => true, _ => false } }\n",
    "beside_fn": "fn NAME() -> Int { 1 }\nfn bad() -> Bool { NAME::Red == NAME::Red }\n",
}
REVIEWED |= {
    f"owner_{name}_{read}": (used.replace("NAME", name), "use replies;\ntype NAME = | Red | Blue\n".replace("NAME", name)
                             + f"impl {name} {{ fn f() -> Int {{ 99 }} }}\n"
                             + STEP.replace("NEXT", "State { ok: replies::bad() }"), "refused", "unverified")
    for name in ("u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f64", "Rational", "Option", "Int")
    for read, used in OWNED.items()
}
GUARD = """use a::{Color, Red as red, Blue};
struct State { c: Color }
impl State {
    action init() -> State { State { c: Blue } }
    action next(self) -> State { require let red = self.c; self }
}
model stuck { init = State::init; next = State::next; }
"""
BOUND = """use a::{Color, Red as Blue};
const C: Color;
struct State { x: Bool }
impl State {
    action init() -> State { State { x: false } }
    action next(self) -> State { self }
    fn holds(self) -> Bool { C == Color::Red }
    fn fails(self) -> Bool { C == Color::Blue }
}
model holds { const C = Blue; init = State::init; next = State::next; invariants = [State::holds]; }
model fails { ..holds; invariants = [State::fails]; }
"""
EFFECT = COLOR + """effect Net { action new() -> Self; }
struct Mem { sent: Bool }
impl Net for Mem { action new() -> Mem { Mem { sent: false } } }
"""
WIRED = """use a::{Color, Red as red, Blue, Net, Mem};
struct State { c: Color, net: any Net }
impl State {
    action init() -> State { let net = Net::new(); State { c: Blue, net } }
    action next(self) -> State { self }
    fn holds(self) -> Bool { match self.c { red => false, _ => true } }
    fn fails(self) -> Bool { match self.c { red => true, _ => false } }
}
model holds { type Net = Mem; init = State::init; next = State::next; invariants = [State::holds]; }
model fails { ..holds; invariants = [State::fails]; }
"""


def import_names(exercise: Exercise) -> None:
    both = Comparison(exercise, "import_names")
    for name, ((files, before, predicates), reads) in CASES.items():
        for route, read in zip(ROUTES, reads, strict=True):
            source = both.place(f"{name}_{route}", files, entry(before, predicates, route))
            both.expect(f"{name}/{route}", source, "holds", "ok", "verified-full" if read == "y" else "unverified")
            both.expect(f"{name}/{route}", source, "fails", "invariant", "refuted" if read == "y" else "unverified")
    for name, (files, before, predicates) in MISSING.items():
        for route in ROUTES:
            source = both.place(f"{name}_{route}", files, entry(before, predicates, route))
            both.expect(f"{name}/{route}", source, "holds", "refused", "unverified")
    for route, (more, _) in ROUTES.items():
        for name, (replies, text, kind, status) in REVIEWED.items():
            source = both.place(f"reviewed_{name}_{route}", {"replies": replies}, text + more)
            both.expect(f"reviewed_{name}/{route}", source, "m", kind, status)
        source = both.place(f"guard_{route}", {"a": COLOR}, GUARD + more)
        both.expect(f"guard/{route}", source, "stuck", "deadlock", "refuted")
        source = both.place(f"bound_{route}", {"a": COLOR}, BOUND + more)
        both.expect(f"bound/{route}", source, "holds", "ok", "verified-full")
        both.expect(f"bound/{route}", source, "fails", "invariant", "refuted")
    source = both.place("effect", {"a": EFFECT}, WIRED)
    both.expect("effect", source, "holds", "ok", "verified-full")
    both.expect("effect", source, "fails", "invariant", "refuted")

    for name in ("renamed", "lowercase", "short_struct", "short_variant", "callee", "alias_same_file", "self_import",
                 "ok_local"):
        (files, before, predicates), _ = CASES[name]
        both.late(name, files, before, "(" + " && ".join(predicates) + ")")
    both.finish()
