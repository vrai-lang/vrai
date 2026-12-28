"""Compare ordinary Spock with Lean before the CLI can hide a disagreement on a small model."""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import Comparison, entry

if TYPE_CHECKING:
    from exercise import Exercise

CHAR = """type Char = 0..=5;
fn small() -> Bool { all c: Char { c <= 5 } }
"""
ENTRY = "use lib;\ntype Char = 10..=12;"
VARIANT = "type E = | x | y\n"
GENERIC = "fn id<T>(v: T) -> T { v }\n"
RANDOM = "use lib::*;\n" + GENERIC + """struct S { ok: Bool, n: Int }
impl S {
    action init() -> S { S { ok: true, n: 1 } }
    action next(self) -> S {
        random x in {id(99)} {
            match self.n { x => S { ok: x == 1, n: self.n } }
        }
    }
    fn holds(self) -> Bool { self.ok }
}
model holds { init = S::init; next = S::next; invariants = [S::holds]; }
"""
GHOST = "use lib::*;\n" + GENERIC + """struct B { #g: Int, x: Int }
fn test(b: B) -> Bool { BODY }
"""


def linker_binders(exercise: Exercise) -> None:
    both = Comparison(exercise, "linker_binders")

    def check(name: str, lib: str, text: str) -> None:
        source = both.place(name, {"lib": lib}, text)
        both.expect(name, source, "holds", "ok", "verified-full")
        both.expect(name, source, "fails", "invariant", "refuted")

    for route in ("pinned", "fallback"):
        check(f"char_{route}", CHAR, entry(ENTRY, ["lib::small()"], route))
        check(f"int_{route}", VARIANT, entry("""use lib::*;
fn test(n: Int) -> Bool { let x = 99; match n { x => x == 1 } }
""", ["test(1)"], route))
        check(f"constructor_{route}", VARIANT, entry("""use lib::*;
fn first(e: E) -> Bool { let x = 99; match e { x => x == 99, _ => false } }
""", ["first(E::x)", "!first(E::y)"], route))
    check("tuple", VARIANT, entry("""use lib::{E, x};
fn test() -> Bool { let x = 99; match (1, 2) { (x, _) => x == 1 } }
""", ["test()"], "fallback"))
    for value, kind, status in ((1, "ok", "verified-full"), (99, "invariant", "refuted")):
        source = both.place(f"random_{value}", {"lib": VARIANT}, RANDOM.replace("x == 1", f"x == {value}"))
        both.expect(f"random_{value}", source, "holds", kind, status)
    # The effects linker cannot infer a generic call's result. A renamed constructor
    # must never become a fresh variable under its flattened name.
    source = both.place("unknown", {"lib": VARIANT}, RANDOM.replace("match self.n", "match id(self.n)")
                        .replace("x == 1", "x == 99"))
    both.expect("unknown", source, "holds", "invariant", "unverified")
    for name, body in (("let", "let B { #g, x } = id(b); g == 1 && x == 2"),
                       ("match", "match id(b) { B { #g, x } => g == 1 && x == 2 }")):
        check(f"ghost_{name}", "const g: Int = 99;\n",
              entry(GHOST.replace("BODY", body), ["test(B { #g: 1, x: 2 })"], "pinned"))

    both.late("char", {"lib": CHAR}, ENTRY, "lib::small()")
    both.late("binder", {"lib": VARIANT}, "use lib::*;", "{ let x = 99; match 1 { x => x == 1 } }")
    both.finish()
