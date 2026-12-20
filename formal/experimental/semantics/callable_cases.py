"""Generate the F0014 callable admission matrix from source fragments.

The variants differ by callable site and expression. Rust supplies decisions
through rust_controls.py. This generator neither predicts nor edits them.
"""
import argparse
from collections.abc import Iterator
from pathlib import Path

FIXTURES = Path(__file__).with_name("fixtures")
PREFIX = "var7_site_"

BOUND = """effect E { action new() -> Self; action tick(self) -> Self; }
struct H { n: Int }
impl E for H {
  action new() -> Self { H { n: 0 } }
  action tick(self) -> Self { self }
}
struct S { e: any E }
impl S {
  action start() -> S { let e = E::new(); S { e } }
  action go(self) -> S { let x = self.e.tick(); Self { e: x } }
}
model m { type E = H; init = S::start; next = S::go; deadlock = false; }
"""

UNBOUND = """effect E { action new() -> Self; }
struct S { n: Int }
impl S {
  action start() -> Self { S { n: 0 } }
  action go(self) -> Self { self }
}
model m { init = S::start; next = S::go; deadlock = false; }
"""


def helper(body: str, base: str = BOUND) -> str:
    return base.replace("impl E for H {", "impl E for H {\n  fn helper(self) -> Bool { " + body + " }")


def pure_sites(body: str, unit: str = BOUND) -> Iterator[tuple[str, str]]:
    method = "fn blind(self) -> Bool { " + body + " }"
    yield "free", "fn blind() -> Bool { " + body + " }\n" + helper("blind()", unit)
    yield "handler", helper(body, unit)
    yield "state", unit.replace("impl S {", "impl S {\n  " + method)
    yield "method", "struct T { n: Int }\nimpl T { " + method + " }\n" + unit
    yield "derived", "struct T { n: Int, b: Bool = { let tmp = 0; " + body + " } }\n" + unit


def cases() -> Iterator[tuple[str, str]]:
    valid = "all x: Bool { true }"
    wildcard = "all _: Bool { true }"
    for name, body in (
        ("wild", wildcard),
        ("int", "all x: Int { true }"),
        ("part", "all (x,y) in {(1,2)}, z in {x} { true }"),
        ("whole", "all xy in {(1,2)}, z in {xy} { true }"),
        ("bool", valid),
        ("shadow", "let (v,v) = (true, 1); v"),
        ("last", "let (v,v) = (1, true); v"),
        ("guard", "require true; true"),
        ("value", "step()"),
        ("call", "pureCall()"),
    ):
        # The placement filter independently excludes scalar free actions in
        # a bound model. Use the same unbound unit for both call-position twins.
        unit = BOUND
        if name in ("value", "call"):
            callee = "action step()" if name == "value" else "fn pureCall()"
            unit = (callee + " -> Bool { true }\n" + BOUND[:BOUND.index("struct S")] +
                    UNBOUND[UNBOUND.index("struct S"):])
        for site, source in pure_sites(body, unit):
            yield site + "_" + name, source

    for name, body in (
        ("discard", "let _ = one_of({1, 2}); true"),
        ("tuple", "let (x,y) = one_of({(1,2)}); true"),
        ("chosen", "let x = one_of({1, 2}); x == x"),
        ("tail", valid),
        ("binding", "let x = " + valid + "; x"),
        ("wild", "let x = " + wildcard + "; x"),
    ):
        action = "action blind() -> Bool { " + body + " }"
        yield "action_" + name, action + "\n" + UNBOUND
        yield "static_" + name, "impl S { " + action + " }\n" + UNBOUND
        yield "operation_" + name, BOUND.replace("impl E for H {", "impl E for H {\n  " + action)

    for name, body in (("wild", wildcard), ("bool", valid)):
        method = "fn blind(self) -> Bool { " + body + " }"
        yield "unused_" + name, "fn blind() -> Bool { " + body + " }\n" + BOUND
        yield "unbound_" + name, UNBOUND.replace("impl S {", "impl S {\n  " + method)
        yield "carrier_" + name, "struct T { e: any E }\nimpl T { " + method + " }\n" + BOUND
        yield "variant_" + name, "type T = A | B;\nimpl T { " + method + " }\n" + BOUND
        yield "atom_" + name, ("type T;\nimpl T { " + method + " }\n" +
                                BOUND.replace("model m {", "model m { type T = {a, b};"))
        yield "assume_" + name, ("fn blind() -> Bool { " + body + " }\n" +
                                BOUND.replace("model m {", "model m { assumptions = [blind];"))
        yield "const_" + name, ("const C: Bool;\n" +
                               BOUND.replace("model m {", "model m { const C = " + body + ";"))

    # A declaration named Self cannot override either owner or supply one to a free function.
    for name, domain in (("self", "Self"), ("nested", "Set<Self>")):
        body = "all x: " + domain + " { true }"
        collision = "type Self = Bool;\n"
        yield "free_" + name, collision + "fn blind() -> Bool { " + body + " }\n" + helper("blind()")
        for site, source in (("handler", helper(body)), ("method", dict(pure_sites(body))["method"])):
            yield site + "_" + name, collision + source
            yield site + "_" + name + "_ok", (collision + source.replace("n: Int", "n: Bool")
                                                .replace("n: 0", "n: false"))

    for name, head in (("fixed", "i8"), ("ordinary", "Finite")):
        for site, source in pure_sites("all x: Alias { true }"):
            yield site + "_" + name, "type " + head + " = Bool;\ntype Alias = " + head + ";\n" + source
    for name, ty in (("scalar", "Int"), ("bool", "Bool")):
        atom = "0" if ty == "Int" else "true"
        pred = "fn check() -> " + ty + " { " + atom + " }"
        yield "assumes_" + name, pred + "\n" + BOUND.replace("model m {", "model m { assumptions = [check];")
        inv = pred.replace("check()", "check(self)")
        yield "invariant_" + name, (BOUND.replace("impl S {", "impl S { " + inv)
                                   .replace("model m {", "model m { invariants = [S::check];"))
    for name, bound in (("wild", "{ let q = " + wildcard + "; 1 }"), ("ok", "1")):
        for site, source in pure_sites("let x: 0..=" + bound + " = 0; true"):
            yield site + "_range_" + name, source
        yield "signature_" + name, "fn blind(x: Set<0..=" + bound + ">) -> Bool { true }\n" + BOUND

    for name, decl in (
        ("alias_self", "type A = Self;"),
        ("alias_nested", "type A = Set<Self>;"),
        ("alias_bool", "type A = Set<Bool>;"),
        ("field_self", "struct T { x: Self }"),
        ("field_bool", "struct T { x: Bool }"),
        ("variant_self", "type T = A(Self) | B;"),
        ("variant_bool_field", "type T = A(Bool) | B;"),
        ("missing_atoms", "type T;"),
        ("generic_field", "struct T<A> { f: A, b: Bool = true }"),
        ("generic_impl", "struct T<A> { f: A }\nimpl T { fn testFn(self) -> Bool { " + wildcard + " } }"),
        ("builtin_template", "impl Int { fn testFn(self) -> Bool { " + wildcard + " } }"),
        ("alias_template", "type T = Int;\nimpl T { fn testFn(self) -> Bool { " + wildcard + " } }"),
    ):
        yield name, decl + "\n" + BOUND
    yield "reserved", BOUND.replace("H", "Option")
    yield "builtin", "impl Int { fn spare(self) -> Bool { true } }\n" + BOUND


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    expected = set()
    for name, source in cases():
        path = FIXTURES / (PREFIX + name + ".spock")
        if path in expected:
            raise SystemExit(f"duplicate case {name}")
        expected.add(path)
        if args.write:
            path.write_text(source)
        elif not path.is_file() or path.read_text() != source:
            raise SystemExit(f"{path.name} differs from its generated source")
    extra = set(FIXTURES.glob(PREFIX + "*.spock")) - expected
    if extra:
        raise SystemExit(f"stale callable cases {sorted(extra)}")
    print(f"{len(expected)} callable cases")


if __name__ == "__main__":
    main()
