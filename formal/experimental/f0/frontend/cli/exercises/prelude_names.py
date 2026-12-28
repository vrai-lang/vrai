"""A declaration in another file never takes over a name that Spock reads itself.

Three linkers rename what a file declares or imports. Each source below runs through all of them. Every
predicate is true in ordinary Spock, so `holds` has a proof and `fails`, which denies their conjunction, is
refuted. A linker that takes a built-in name for a declaration gives one of the two another verdict.
"""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import ROUTES, Case, Comparison, entry

if TYPE_CHECKING:
    from exercise import Exercise

REPLY = """type Reply = | Some(Int) | None
struct Both { reply: Reply, option: Option<Int> }
impl Reply {
    fn is_some(self) -> Bool { false }
    fn is_none(self) -> Bool { false }
    fn unwrap_or(self, d: Int) -> Int { 99 }
}
fn call() -> Bool { Some(1).is_some() }
fn local() -> Bool { let x = Some(1); x.is_some() }
fn payload() -> Bool { Some(1).unwrap_or(0) == 1 }
fn branch() -> Bool { let o = if true { None } else { Some(1) }; o.is_none() }
fn nothing() -> Option<Int> { None }
fn silence() -> Reply { None }
fn returned() -> Bool { nothing().is_none() && !silence().is_none() }
fn compared() -> Bool { nothing() == None && None == silence() && silence() == Reply::None }
fn field() -> Bool { let b = Both { reply: None, option: None }; !b.reply.is_none() && b.option.is_none() }
fn qualified() -> Bool { !Reply::Some(1).is_some() && Reply::Some(1) != Reply::None }
"""
# The pinned linker reads no constructor pattern of such a variant.
ARMS = """fn heard(r: Reply) -> Int { match r { Some(n) => n, None => 0 } }
fn found(o: Option<Int>) -> Int { match o { Some(n) => n, None => 0 } }
fn arms() -> Bool { heard(Reply::Some(3)) == 3 && heard(None) == 0 && found(Some(4)) == 4 && found(None) == 0 }
"""
INSIDE = [f"reply::{name}()" for name in
          ("call", "local", "payload", "branch", "returned", "compared", "field", "qualified")]
BARE = ["Some(1).is_some()", "Some(1).unwrap_or(0) == 1"]

WIDTHS = """type u8 = | Start | Stop
type i64 = | Low | High
struct Counter { n: u8, m: i64 }
fn top() -> Counter { Counter { n: 254u8, m: -1i64 } }
fn stepped() -> Bool { top().n + 1u8 == 255u8 && top().m < 0i64 }
fn wide(x: u8) -> Bool { x >= 254u8 }
fn argument() -> Bool { wide(top().n) }
fn named() -> Bool { u8::Start != u8::Stop && i64::Low != i64::High }
"""
OPEN = """type Char = | Left | Right
type String = | Short
struct Rational { n: Int }
type f64 = | Half
struct Kept { c: Char, s: String, r: Rational, f: f64 }
fn kept() -> Kept { Kept { c: Left, s: Short, r: Rational { n: 7 }, f: Half } }
fn chars() -> Bool { { c for c: Char }.len() == 2 }
fn others() -> Bool { kept().r.n == 7 && kept().c == Char::Left && kept().f == f64::Half && kept().s == Short }
"""
CALLS = """fn maps(a: Set<Int>, b: Set<Int>) -> Set<Map<Int, Int>> { {} }
fn empty(a: Set<Int>, b: Set<Int>) -> Set<Map<Int, Int>> { {} }
fn check() -> Bool { maps({1}, {2}).len() == 1 }
"""
FLAG = "type Flag = | Off | On\ntype Reply = | Some(Int) | None\nimpl Reply { fn is_some(self) -> Bool { false } }\n"
PLAIN = """fn some() -> Bool { Some(1).is_some() }
fn nothing() -> Option<Int> { None }
fn none() -> Bool { nothing().is_none() }
"""

CASES: dict[str, Case] = {
    "module": ({"reply": REPLY}, "use reply;", INSIDE),
    "module_qualified": ({"reply": REPLY}, "use reply;", [
        *BARE, "!reply::Reply::Some(1).is_some()", "!reply::Some(1).is_some()", "!reply::silence().is_none()"]),
    "alias": ({"reply": REPLY}, "use reply as other;", ["other::call()", "other::branch()", *BARE]),
    "glob": ({"reply": REPLY}, "use reply::*;", [
        *BARE, "call()", "branch()", "!Reply::Some(1).is_some()", "Reply::None == silence()", "silence() == None"]),
    "selected": ({"reply": REPLY}, "use reply::{Reply, Some, None, silence, nothing};", [
        *BARE, "!Reply::Some(1).is_some()", "silence() == None", "nothing() == None"]),
    "reexported": ({"reply": REPLY, "middle": """use reply::*;
fn far() -> Bool { Some(1).is_some() && nothing() == None && silence() == None }
"""}, "use middle;", ["middle::far()", "!middle::Reply::Some(1).is_some()", *BARE]),
    "entry_declares": ({"plain": PLAIN}, "use plain;\n" + REPLY, [
        "plain::some()", "plain::none()", "call()", "branch()", "compared()", "qualified()"]),
    "arms": ({"reply": REPLY + ARMS}, "use reply;", ["reply::arms()", "reply::call()"]),
    "widths": ({"wide": WIDTHS}, "use wide;", ["wide::stepped()", "wide::argument()", "wide::named()"]),
    "widths_glob": ({"wide": WIDTHS}, "use wide::*;", ["stepped()", "{ x for x: u8 }.len() == 2"]),
    "open_types": ({"open": OPEN}, "use open;", ["open::chars()", "open::others()"]),
    "calls": ({"calls": CALLS}, "use calls;", ["calls::check()", "maps({1}, {2}).len() == 1"]),
    "call_glob": ({"calls": CALLS}, "use calls::*;", ["check()", "maps({1}, {2}).len() == 1"]),
    "call_alias": ({"calls": CALLS}, "use calls::{empty as maps};", ["maps({1}, {2}).len() == 1"]),
    "type_alias": ({"flag": FLAG}, "use flag::{Flag as Int};", ["{ x for x: Int }.len() == 2"]),
    "option_alias": ({"flag": FLAG}, "use flag::{Reply as Option};", ["Option::Some(1).is_some()"]),
}
RECORDS = """type Reply = | Some { x: Int } | None { y: Int }
fn made() -> Reply { Some { x: 1 } }
fn gone() -> Reply { None { y: 2 } }
fn read(r: Reply) -> Int { match r { Some { x } => x, None { y } => y } }
fn compared() -> Bool { made() == Some { x: 1 } }
"""
CASES["records"] = ({"reply": RECORDS}, """use reply;
type Other = | Some { x: Int } | Empty
fn own() -> Other { Some { x: 5 } }
""", ["reply::read(reply::made()) == 1", "reply::read(reply::gone()) == 2", "reply::compared()",
      "own() == Other::Some { x: 5 }"])


def loose(constructors: str, made: str) -> str:
    return f"type Reply = {constructors}\nfn loose() -> Bool {{ let x = {made}; x == Reply::{made} }}\n"


# Without an expected type these are no constructor, not even the only one of that name.
LOOSE = {
    "record_some": loose("| Some { x: Int } | None", "Some { x: 1 }"),
    "record_none": loose("| None { x: Int } | Other", "None { x: 1 }"),
    "call_none": loose("| Some | None(Int)", "None(1)"),
    "bare_some": loose("| Some | Other", "Some"),
}
# From the review of PR 1662. The entry's constructor was taken in `make`, so `ok` was proved.
LIB = """type Other = | NAME { x: Int } | Empty
impl Other {
    fn val(self) -> Int {
        match self {
            OTHERNAME { x } => x + 10,
            OTHEREmpty => 0,
        }
    }
}
fn make() -> Int {
    let r = NAME { x: 1 };
    r.val()
}
"""
MAIN = """use lib;
type Reply = | NAME { x: Int } | Empty
impl Reply {
    fn val(self) -> Int {
        match self {
            REPLYNAME { x } => x + 99,
            REPLYEmpty => 0,
        }
    }
}
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { lib::make() == 100 }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"""
# Ordinary Spock refuses these, so no route may give a verdict.
REFUSED: dict[str, Case] = {
    **{f"{name}_imported": ({"reply": text}, "use reply;\n" + text.splitlines()[0] + "\n", ["reply::loose()"])
       for name, text in LOOSE.items()},
    **{f"{name}_entry": ({}, text, ["loose()"]) for name, text in LOOSE.items()},
    "width_domain": ({"wide": WIDTHS + "fn count() -> Int { { x for x: u8 }.len() }\n"}, "use wide;",
                     ["wide::count() == 2"]),
    "width_quantified": ({"wide": WIDTHS + "fn few() -> Bool { all x: u8 { x == u8::Start || x == u8::Stop } }\n"},
                         "use wide;", ["wide::few()"]),
    "untyped_none": ({"reply": REPLY + "fn loose() -> Bool { let x = None; !x.is_none() }\n"}, "use reply;",
                     ["reply::loose()"]),
}
# Spock refuses a `None` or an empty collection whose type nothing decides. Each comes with the same source where a
# type is written, which has to keep its proof. From the reviews of PRs 1805 and 1633.
UNDECIDED = {
    "sequence": ("[None].len() == 1", "{ let xs: Seq<Option<Int>> = [None]; xs.len() == 1 }"),
    "set": ("{None}.len() == 1", "{ let xs: Set<Option<Int>> = {None}; xs.len() == 1 }"),
    "let": ("{ let x = None; true }", "{ let x: Option<Int> = None; x.is_none() }"),
    "tuple": ("{ let (a, b) = (None, 1); b == 1 }",
              "{ let p: (Option<Int>, Int) = (None, 1); let (a, b) = p; b == 1 }"),
    "tuple_equal": ("(None, 1) == (None, 1)", "{ let p: (Option<Int>, Int) = (None, 1); p == (None, 1) }"),
    "member": ("None in {None}", "{ let xs: Set<Option<Int>> = {None}; None in xs }"),
    "member_empty": ("!(None in {})", "!(None in {Some(1)})"),
    "equal": ("[None] == [None]", "{ let xs: Seq<Option<Int>> = [None]; xs == [None] }"),
    "concat": ("([None] ++ [None]).len() == 2", "{ let xs: Seq<Option<Int>> = [None]; (xs ++ [None]).len() == 2 }"),
    "union": ("({None} | {None}).len() == 1", "{ let xs: Set<Option<Int>> = {None}; (xs | {None}).len() == 1 }"),
    "match": ("match [None] { _ => true }", "{ let xs: Seq<Option<Int>> = [None]; match xs { _ => true } }"),
    "comprehension": ("{ x for x in {None} }.len() == 1",
                      "{ let xs: Set<Option<Int>> = {None}; { x for x in xs }.len() == 1 }"),
    "quantified": ("all x in {None} { true }", "{ let xs: Set<Option<Int>> = {None}; all x in xs { true } }"),
    "callback": ("{None}.all(fn(x) { true })", "{ let xs: Set<Option<Int>> = {None}; xs.all(fn(x) { true }) }"),
    "some": ("Some(None).is_some()", "{ let o: Option<Option<Int>> = Some(None); o.is_some() }"),
    "map_value": ("{1 -> None}.len() == 1", "{ let m: Map<Int, Option<Int>> = {1 -> None}; m.len() == 1 }"),
    "map_key": ("{None -> 1}.len() == 1", "{ let m: Map<Option<Int>, Int> = {None -> 1}; m.len() == 1 }"),
    "nested_empty": ("[[]].len() == 1", "{ let xs: Seq<Seq<Int>> = [[]]; xs.len() == 1 }"),
}
EFFECT = REPLY + """effect Net { action new() -> Self; action send(self) -> Self; }
struct Mem { sent: Bool }
impl Net for Mem {
    action new() -> Mem { Mem { sent: false } }
    action send(self) -> Mem { Mem { sent: true } }
}
"""
# The smallest effect whose claim the third linker proved wrongly.
SMALL = """type Reply = | Some(Int) | None
type u8 = | Start | Stop
impl Reply { fn is_some(self) -> Bool { false } }
fn call() -> Bool { Some(1).is_some() }
fn count() -> Int { COUNT }
effect Net { action new() -> Self; }
struct Mem { sent: Bool }
impl Net for Mem { action new() -> Mem { Mem { sent: false } } }
"""
STILL = """use small;
struct State { net: any small::Net }
impl State {
    action init() -> State { let net = small::Net::new(); State { net } }
    action next(self) -> State { self }
    fn holds(self) -> Bool { small::call() }
    fn fails(self) -> Bool { !small::call() }
    fn counts(self) -> Bool { small::count() == 2 }
}
model holds { type small::Net = small::Mem; init = State::init; next = State::next; invariants = [State::holds]; }
model fails { ..holds; invariants = [State::fails]; }
model counts { ..holds; invariants = [State::counts]; }
"""
STATELESS = """use reply;
fn not_call() -> Bool { !reply::call() }
model holds { assumptions = [reply::call, reply::branch]; }
model fails { assumptions = [not_call]; }
"""
COUNTER = """type u8 = | Start | Stop
struct Counter { n: u8 }
impl Counter {
    fn init() -> Counter { Counter { n: 254u8 } }
    fn step(self) -> Counter { if self.n < 255u8 { Counter { n: self.n + 1u8 } } else { self } }
    fn ok(self) -> Bool { self.n >= 254u8 }
    fn low(self) -> Bool { self.n < 255u8 }
}
"""
COUNTED = """use wide;
struct State { c: wide::Counter }
impl State {
    action init() -> State { State { c: wide::Counter::init() } }
    action next(self) -> State { State { c: self.c.step() } }
    fn ok(self) -> Bool { self.c.ok() }
    fn low(self) -> Bool { self.c.low() }
}
model holds { init = State::init; next = State::next; invariants = [State::ok]; }
model fails { ..holds; invariants = [State::low]; }
"""
# The state is the imported struct itself. Its field is an integer, so it takes no constructor of the variant.
OWNED = """type u8 = | Start | Stop
struct Counter { n: u8 }
impl Counter {
    action init() -> Counter { Counter { n: FIRST } }
    action next(self) -> Counter { Counter { n: SECOND } }
    fn ok(self) -> Bool { self.n == FIRST || self.n == SECOND }
    fn first(self) -> Bool { self.n == FIRST }
}
"""
OWNER = """use m;
model holds { init = m::Counter::init; next = m::Counter::next; invariants = [m::Counter::ok]; }
model fails { ..holds; invariants = [m::Counter::first]; }
"""
WIRED = """use reply;
struct State { net: any reply::Net }
impl State {
    action init() -> State { let net = reply::Net::new(); State { net } }
    action next(self) -> State { let net = self.net.send(); State { ..self, net } }
    fn holds(self) -> Bool { reply::call() && reply::branch() && reply::returned() }
    fn fails(self) -> Bool { !(reply::call() && reply::branch() && reply::returned()) }
}
model holds { type reply::Net = reply::Mem; init = State::init; next = State::next; invariants = [State::holds]; }
model fails { ..holds; invariants = [State::fails]; }
"""


def prelude_names(exercise: Exercise) -> None:
    both = Comparison(exercise, "prelude_names")
    place, expect = both.place, both.expect
    for name, (files, before, predicates) in CASES.items():
        for route in ROUTES:
            source = place(f"{name}_{route}", files, entry(before, predicates, route))
            expect(f"{name}/{route}", source, "holds", "ok", "verified-full")
            expect(f"{name}/{route}", source, "fails", "invariant", "refuted")
    for name, (files, before, predicates) in REFUSED.items():
        for route in ROUTES:
            source = place(f"{name}_{route}", files, entry(before, predicates, route))
            for model in ("holds", "fails"):
                expect(f"{name}/{route}", source, model, "refused", "unverified")
    for route in ("pinned", "imports"):
        for name, (loose, _) in UNDECIDED.items():
            source = place(f"undecided_{name}_{route}", {}, entry("", [loose], route))
            expect(f"undecided_{name}/{route}", source, "holds", "refused", "unverified")
        source = place(f"decided_{route}", {}, entry("", [typed for _, typed in UNDECIDED.values()], route))
        expect(f"decided/{route}", source, "holds", "ok", "verified-full")
        expect(f"decided/{route}", source, "fails", "invariant", "refuted")
    for route, (more, _) in ROUTES.items():
        for name in ("Some", "None"):
            # The third linker reads the arms only with their type.
            for qualify in (False, True):
                lib, text = (source.replace("OTHER", "Other::" if qualify else "")
                             .replace("REPLY", "Reply::" if qualify else "").replace("NAME", name)
                             for source in (LIB, MAIN))
                label = f"reviewed_{name}_{'qualified' if qualify else 'bare'}"
                source = place(f"{label}_{route}", {"lib": lib}, text + more)
                expect(f"{label}/{route}", source, "m", "refused", "unverified")
    for name, files, text in (("effect", {"reply": EFFECT}, WIRED),
                              ("small_effect", {"small": SMALL.replace("COUNT", "2")}, STILL),
                              ("counter", {"wide": COUNTER}, COUNTED)):
        source = place(name, files, text)
        expect(name, source, "holds", "ok", "verified-full")
        expect(name, source, "fails", "invariant", "refuted")
    for route, (more, _) in ROUTES.items():
        for name, first, second, outcomes in (
                ("owned_constructors", "u8::Start", "u8::Stop", (("refused", "unverified"), ("refused", "unverified"))),
                ("owned_numbers", "254u8", "255u8", (("ok", "verified-full"), ("invariant", "refuted")))):
            text = OWNED.replace("FIRST", first).replace("SECOND", second)
            source = place(f"{name}_{route}", {"m": text}, OWNER + more)
            for model, (kind, status) in zip(("holds", "fails"), outcomes):
                expect(f"{name}/{route}", source, model, kind, status)
    source = place("width_effect", {"small": SMALL.replace("COUNT", "{ x for x: u8 }.len()")}, STILL)
    expect("width_effect", source, "counts", "refused", "unverified")
    source = place("stateless", {"reply": REPLY}, STATELESS)
    expect("stateless", source, "holds", "ok", "assumptions-checked")
    expect("stateless", source, "fails", "assumption", "assumptions-refuted")

    for name, use, predicate in (
            ("call", "use reply;", "reply::call()"), ("branch", "use reply;", "reply::branch()"),
            ("payload", "use reply;", "reply::payload()"), ("glob", "use reply::*;", "Some(1).is_some()")):
        both.late(name, {"reply": REPLY}, use, predicate)
    both.finish()
