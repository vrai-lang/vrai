"""A source with imports may not declare a name that Spock reads itself, nor take one over beside another file.

The linkers give the declarations of another file qualified names and leave a built-in name as written. A use of
such a name would read as the built-in one, and a declaration of the entry would reach the uses in the other file.
The reader refuses both. Each source runs through the three linkers. Ordinary Spock answers each as written here, and
the reader gives no verdict.
"""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import ROUTES, Case, Comparison, entry

if TYPE_CHECKING:
    from exercise import Exercise

REPLY = """type Reply = | Some(Int) | None
impl Reply {
    fn is_some(self) -> Bool { false }
    fn unwrap_or(self, d: Int) -> Int { 99 }
}
fn call() -> Bool { Some(1).is_some() }
fn payload() -> Bool { Some(1).unwrap_or(0) == 1 }
fn branch() -> Bool { let o = if true { None } else { Some(1) }; o.is_none() }
"""
WIDTHS = """type u8 = | Start | Stop
type i64 = | Low | High
struct Counter { n: u8, m: i64 }
fn top() -> Counter { Counter { n: 254u8, m: -1i64 } }
fn stepped() -> Bool { top().n + 1u8 == 255u8 && top().m < 0i64 }
fn named() -> Bool { u8::Start != u8::Stop && i64::Low != i64::High }
"""
CALLS = """fn maps(a: Set<Int>, b: Set<Int>) -> Set<Map<Int, Int>> { {} }
fn check() -> Bool { maps({1}, {2}).len() == 1 }
"""
PLAIN = """fn some() -> Bool { Some(1).is_some() }
"""

# Ordinary Spock accepts these and finds every predicate true.
ACCEPTED: dict[str, Case] = {
    "module": ({"reply": REPLY}, "use reply;", ["reply::call()", "reply::payload()", "reply::branch()"]),
    "glob": ({"reply": REPLY}, "use reply::*;", ["Some(1).is_some()", "call()"]),
    "selected": ({"reply": REPLY}, "use reply::{Reply, Some};", ["Some(1).is_some()"]),
    "widths": ({"wide": WIDTHS}, "use wide;", ["wide::stepped()", "wide::named()"]),
    "widths_glob": ({"wide": WIDTHS}, "use wide::*;", ["stepped()"]),
    "calls": ({"calls": CALLS}, "use calls;", ["calls::check()"]),
    "constant": ({"m": "const None: Int = 1;\nfn one() -> Bool { true }\n"}, "use m;", ["m::one()"]),
    "function": ({"m": "fn None() -> Int { 1 }\nfn one() -> Bool { true }\n"}, "use m;", ["m::one()"]),
    **{f"entry_{name}": ({"plain": PLAIN}, f"use plain;\n{declared}\n", ["plain::some()"]) for name, declared in (
        ("result", "type Result = | Win | Lose"), ("rational", "struct Rational { n: Int }"), ("char", "type Char = | Left | Right"),
        ("width", "type u8 = | Start | Stop"), ("some", "struct Some { x: Int }"), ("ok", "type Mine = | Ok | Other"))},
}
# Ordinary Spock refuses these.
REFUSED: dict[str, Case] = {
    "width_field": ({"wide": "type u8 = | Start | Stop\nstruct Counter { n: u8 }\n"
                             "fn started() -> Bool { let c = Counter { n: u8::Start }; c.n == u8::Start }\n"},
                    "use wide;", ["wide::started()"]),
    "width_domain": ({"wide": WIDTHS + "fn count() -> Int { { x for x: u8 }.len() }\n"}, "use wide;",
                     ["wide::count() == 2"]),
    "int": ({"lib": "type Int = | A | B\nfn f() -> Int { 1 }\n"}, "use lib;", ["lib::f() == 1"]),
    "option": ({"lib": "type Option = | A | B\nfn f() -> Option<Int> { None }\n"}, "use lib;",
               ["lib::f() == None"]),
}


def prelude_refusals(exercise: Exercise) -> None:
    both = Comparison(exercise, "prelude_refusals")
    for cases, kinds in ((ACCEPTED, ("ok", "invariant")), (REFUSED, ("refused", "refused"))):
        for name, (files, before, predicates) in cases.items():
            for route in ROUTES:
                source = both.place(f"{name}_{route}", files, entry(before, predicates, route))
                for model, kind in zip(("holds", "fails"), kinds):
                    both.expect(f"{name}/{route}", source, model, kind, "unverified")
    # Past the states that the engine explores first, so a proof would be the only answer.
    for name, use, predicate in (
            ("call", "use reply;", "reply::call()"), ("branch", "use reply;", "reply::branch()"),
            ("payload", "use reply;", "reply::payload()"), ("glob", "use reply::*;", "Some(1).is_some()")):
        both.late(name, {"reply": REPLY}, use, predicate)
    both.finish()
