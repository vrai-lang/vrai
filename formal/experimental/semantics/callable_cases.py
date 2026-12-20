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


def paired_binders() -> Iterator[tuple[str, str]]:
    """The effect declaration is the only change in each pair."""
    plain = UNBOUND.split("\n", 1)[1]
    for name, body in (
        ("wild", "all _: Bool { true }"),
        ("bool", "all x: Bool { true }"),
        ("int", "all x: Int { true }"),
        ("finite", "all x: 0..=2 { true }"),
        ("parts", "all (x,y) in {(1,2)}, z in {x} { true }"),
        ("whole", "all xy in {(1,2)}, z in {xy} { true }"),
        ("shadow", "all (x,y) in {(1,2)}, z in { { let x = 1; x } } { true }"),
        ("nested", "all (x,y) in {(1,2)} { all z in {x} { true } }"),
        ("deep", "if true { true } else { all x: Set<Int> { true } }"),
        ("tuple", "all (x,_) in {(1,2)} { true }"),
        ("scalar", "all x in true { true }"),
        ("seq", "all x in [1,2] { true }"),
        ("wrong", "all (x,y): Bool { true }"),
        ("collection", "all x in {1,2} { true }"),
        ("litpair", "all (x, y) in {1, 2} { true }"),
        ("block", "all x in { { let y = 1; y } } { true }"),
        ("let", "let _ = true; true"),
        ("later", "all x: Bool, y in {x} { true }"),
    ):
        yield "free_" + name, "fn unused() -> Bool { " + body + " }\n" + plain
    for name, domain in (("bad", "Int"), ("ok", "Bool")):
        pred = "all x: " + domain + " { true }"
        member = "fn unused(self) -> Bool { " + pred + " }"
        yield "state_" + name, plain.replace("impl S {", "impl S { " + member)
        yield "action_" + name, "action unused() -> Bool { let p = " + pred + "; p }\n" + plain
        yield "derived_" + name, "struct T { b: Bool = { let n = 0; " + pred + " } }\n" + plain
        yield "other_" + name, "struct T { n: Int }\nimpl T { " + member + " }\n" + plain
        yield "map_" + name, ("fn unused() -> Map<" + domain + ", Bool> { { x -> true for x: " +
                              domain + " } }\n" + plain)
        yield "choice_" + name, "action unused() -> Bool { any x: " + domain + " { true } }\n" + plain
        yield "alias_" + name, ("type A = " + domain + ";\ntype B = Set<A>;\n"
                                "fn unused() -> Bool { all x: B { true } }\n" + plain)
        yield "owner_" + name, ("type Self = Bool;\nstruct T { n: " + domain + " }\n"
                                "impl T { fn unused(self) -> Bool { all x: Set<Self> { true } } }\n" + plain)
        yield "constant_" + name, ("const C: Bool;\n" +
                                   plain.replace("model m {", "model m { const C = " + pred + ";"))


def type_and_key_cases() -> Iterator[tuple[str, str]]:
    """Probe type roots independently of the expression that uses each type."""
    plain = UNBOUND.split("\n", 1)[1]

    def unused(body: str) -> str:
        return "fn unused() -> Bool { " + body + " }\n"

    for suffix, binder, component in (("bad", "_", "Int"), ("ok", "x", "Bool")):
        bound = "0..=(if all " + binder + ": Bool { true } { 1 } else { 0 })"
        for site, source in (
            ("local", unused("let n: @ = 0; true")),
            ("nested", unused("let ns: Set<Option<@>> = {}; true")),
            ("inner", unused("{ let n: @ = 0; true }")),
            ("branch", unused("if true { let x: @ = 0; true } else { false }")),
            ("quant", unused("all y: Bool { let x: @ = 0; true }")),
            ("choice", "action unused() -> Bool { any b: Bool { let n: @ = 0; true } }\n"),
            ("random", "action unused() -> Bool { random b in {true,false} { let n: @ = 0; true } }\n"),
            ("setof", unused("let s = {i for i: @}; true")),
            ("seqof", unused("let s = [i for i: @]; true")),
            ("mapof", unused("let m = {i -> true for i: @}; true")),
            ("any", "action unused() -> Bool { any i: @ { true } }\n"),
            ("param", "fn unused(n: @) -> Bool { true }\n"),
            ("ret", "fn unused() -> @ { 0 }\n"),
            ("domain", unused("all n: @ { true }")),
            ("derived", "struct R { x: Bool, n: @ = 0 }\n"),
            ("field", "struct R { n: @ }\n"),
            ("payload", "type R = A((Bool, @)) | B;\n"),
            ("named", "type R = A { n: @ } | B;\n"),
            ("alias", "type R = (Bool, @);\n"),
            ("lower", unused("let n: (if all " + binder + ": Bool { true } { 0 } else { 1 })..=2 = 1; true")),
            ("closure", unused("let x = (fn(n: @) -> Bool { true })(0); x")),
            ("lambda", unused("let x = (fn(n: Bool) -> @ { 0 })(true); true")),
            ("fnarg", "fn unused(f: fn(@) -> Bool) -> Bool { true }\n"),
            ("fnret", "fn unused(f: fn(Bool) -> @) -> Bool { true }\n"),
            ("generic", "struct Box<A> { n: A }\n" + unused("let x: 0..=(Box::<@> { n: 1 }.n) = 0; true")),
            ("path", "type R<A> = One(A) | Two;\n" + unused("let x = R::<@>::One(0); true")),
            ("fieldmix", "struct R { n: Map<Bool, Option<@>> }\n"),
            ("box", "struct Box<A> { n: @ }\nstruct R { f: Box<Bool> }\n"),
            ("sum", "type Box<A> = A1(@) | A2;\nstruct R { f: Box<Bool> }\n"),
        ):
            yield site + "_" + suffix, source.replace("@", bound) + plain
        # Use literal positive twins where load evaluates the destination
        # type or the effect checker requires a literal range.
        literal = "0..=1" if suffix == "ok" else bound
        yield "const_" + suffix, ("const C: " + literal + ";\n" +
                                  plain.replace("model m {", "model m { const C = 0;"))
        yield "state_" + suffix, plain.replace("n: Int", "n: " + literal)
        yield "binding_" + suffix, ("const C: Bool;\n" + plain.replace(
            "model m {", "model m { const C = if false { let n: " + bound + " = 0; true } else { true };"))
        yield "op_" + suffix, ("effect E { action new() -> Self; fn n(&self) -> @; }\n"
                               "struct H { x: Int }\nimpl E for H {\n"
                               "  action new() -> Self { H { x: 0 } }\n"
                               "  fn n(&self) -> @ { 0 }\n}\n".replace("@", literal) +
                               plain.replace("model m {", "model m { type E = H;"))
        yield "atoms_" + suffix, ("type A;\n" + unused("all x: A { true }") +
                                  (plain.replace("model m {", "model m { type A = {a,b};")
                                   if suffix == "ok" else plain))

        for name, domain in (
            ("bool", "D"),
            ("range", "0..=2" if suffix == "ok" else "Nat"),
            ("pair", "(D, Bool)"),
            ("option", "Option<D>"),
            ("result", "Result<Bool, D>"),
            ("success", "Result<D, Bool>"),
            ("tuple", "(Bool, D, Bool)"),
            ("set", "Set<D>"),
            ("value", "Map<Bool, D>"),
            ("key", "Map<D, Bool>"),
            ("mix", "Option<Result<(Bool, D), Set<Bool>>>"),
        ):
            yield name + "_" + suffix, unused("all x: " + domain.replace("D", component) + " { true }") + plain
        for name, decl in (
            ("record", "struct R { n: D }"),
            ("variant", "type R = A(D) | B;"),
            ("aliased", "type R = Result<D, Bool>;"),
        ):
            yield name + "_" + suffix, (decl.replace("D", component) + "\n" +
                                        unused("all x: R { true }") + plain)
        for name, bindings, correct, wrong in (
            ("map", "b: Bool", "b", "1"),
            ("multi", "a: Bool, b: Bool", "(a,b)", "(b,a)"),
            ("parts", "(a,b) in {(1,2)}", "(a,b)", "(a,a)"),
            ("mixed", "(a,_) in {(1,2)}, b: Bool", "(a,b)", "(b,a)"),
        ):
            key = correct if suffix == "ok" else wrong
            yield name + "_" + suffix, unused("let m = {" + key + " -> true for " + bindings + "}; true") + plain
        yield "shadow_" + suffix, ("type Result = " + component + ";\n" +
                                   unused("all x: Result { true }") + plain)
        domain = "Result" if suffix == "ok" else "Result<Bool, Bool>"
        yield "conflict_" + suffix, ("type Result = Bool;\n" +
                                     unused("all x: " + domain + " { true }") + plain)
        # A local generic called Result takes precedence over the built-in.
        name = "Other" if suffix == "ok" else "Result"
        yield "generic_result_" + suffix, ("struct " + name + "<A,B> { n: Int }\n" +
                                           unused("all x: Result<Bool, Bool> { true }") + plain)

    # Rust leaves these templates deferred and the unbound signature unused.
    for name, decl in (
        ("record", "struct Box<A> { n: @ }"),
        ("variant", "type Box<A> = A1(@) | A2;"),
        ("impl", "struct Box<A> { n: A }\nimpl Box<@> { fn spare(self) -> Bool { true } }"),
        ("operation", "effect E { action new(n: @) -> Self; }"),
    ):
        bound = "0..=(if all _: Bool { true } { 1 } else { 0 })"
        yield "deferred_" + name, decl.replace("@", bound) + "\n" + plain


def template_cases() -> Iterator[tuple[str, str]]:
    """Generic shadows, and storage references at the name walk's depth limit."""
    plain = UNBOUND.split("\n", 1)[1]
    for suffix, field, name in (("bad", "Int", "_"), ("ok", "Bool", "x")):
        for head, params, args in (
            ("Option", "A", "Bool"),
            ("Set", "A", "Bool"),
            ("Map", "A,B", "Bool,Bool"),
            ("Result", "A,B", "Bool,Bool"),
            ("Seq", "A", "Bool"),
        ):
            decl = "struct " + head + "<" + params + "> { n: " + field + " }\n"
            domain = head + "<" + args + ">"
            yield head.lower() + "_" + suffix, (decl + "fn unused() -> Bool { all x: Result<" +
                                                 domain + ", Bool> { true } }\n" + plain)
        for case, decl in (
            ("alias", "type Set<A> = " + field + ";"),
            ("variant", "type Option<A> = SomeValue(" + field + ") | Missing;"),
        ):
            domain = "Set<Bool>" if case == "alias" else "Option<Bool>"
            yield case + "_" + suffix, (decl + "\nfn unused() -> Bool { all x: " +
                                        domain + " { true } }\n" + plain)
        yield "indirect_" + suffix, (
            "struct Set<A> { n: " + field + " }\ntype T = Set<Bool>;\n"
            "struct R { t: T }\nfn unused() -> Bool { all x: R { true } }\n" + plain)
        # A declaration using its parameter needs substitution. Moving it
        # to a different name leaves the ordinary Option domain available.
        shadow = "Option" if suffix == "bad" else "Other"
        yield "dependent_" + suffix, (
            "struct " + shadow + "<A> { n: A, extra: Int }\n"
            "fn unused() -> Bool { all x: Option<Bool> { true } }\n" + plain)
        params = "A,B" if suffix == "bad" else "A"
        yield "arity_" + suffix, (
            "struct Set<" + params + "> { n: Bool }\n"
            "fn unused() -> Bool { all x: Set<Bool> { true } }\n" + plain)
        shadow = "Bool" if suffix == "bad" else "Other"
        yield "bare_" + suffix, (
            "struct " + shadow + "<A> { n: Int }\n"
            "fn unused() -> Int { let p = all b: Bool { true }; 0 }\n" + plain)
        for levels in (4, 64):
            bound = "0..=(if all " + name + ": Bool { true } { 1 } else { 0 })"
            expr = "Box::<Bool> { n: 0 }.n" + " + 0" * levels
            yield "depth" + str(levels) + "_" + suffix, (
                "struct Box<A> { n: " + bound + " }\nstruct R { f: 0..=(" + expr + ") }\n" + plain)


def containment_cases() -> Iterator[tuple[str, str]]:
    """Keep the global type fixed while changing only lexical shadowing."""
    plain = "type A = Bool;\n"
    tail = UNBOUND.split("\n", 1)[1]
    test = "(if all x: A { true } { 1 } else { 0 })"
    bound = "0..=" + test

    def fixture(decl: str, fields: str) -> str:
        return plain + decl + "\nstruct R { " + fields + " }\n" + tail

    for site, source in (
        ("record", "struct Box<P> { n: @ }"),
        ("alias", "type Box<P> = @;"),
        ("positional", "type Box<P> = Present(@) | Absent;"),
        ("named", "type Box<P> = Present { n: @ } | Absent;"),
        ("nested", "struct Box<P> { n: Map<Bool, Option<@>> }"),
        ("transitive", "struct Box<P> { n: @ }\ntype Mid<B> = Box<B>;\nstruct Wrap<C> { v: Mid<C> }"),
    ):
        fields = "v: Wrap<Int>" if site == "transitive" else "v: Box<Int>"
        for suffix, param in (("bad", "A"), ("independent", "B")):
            decl = source.replace("<P>", "<" + param + ">").replace("@", bound)
            yield site + "_" + suffix, fixture(decl, fields)

    for suffix, param in (("bad", "A"), ("independent", "B")):
        decl = "struct Box<" + param + "> { n: " + bound + " }"
        yield "first_" + suffix, fixture(decl, "x: Box<Int>, y: Box<Bool>")
        yield "last_" + suffix, fixture(decl, "x: Box<Bool>, y: Box<Int>")
        lower = decl.replace(bound, test + "..=2")
        yield "lower_" + suffix, fixture(lower, "v: Box<Int>")
        nested = decl.replace("x: A", "x: Option<A>")
        yield "domain_" + suffix, fixture(nested, "v: Box<Int>")
        deep = decl.replace(test, "(" + test + " + 0" * 64 + ")")
        yield "exhausted_" + suffix, fixture(deep, "v: Box<Int>")

    # Finite actual arguments still need substitution. The admission
    # pass must report the unsupported dependency in these valid files.
    box = "struct Box<A> { n: " + bound + " }"
    yield "valid_single", fixture(box, "v: Box<Bool>")
    yield "valid_multiple", fixture(box, "x: Box<Bool>, y: Box<0..=1>")
    yield "valid_indirect", fixture(box + "\ntype Via<T> = Box<T>;", "v: Via<Bool>")

    # No instance, and a field using the parameter outside a range.
    yield "unused", plain + box + "\n" + tail
    independent = "struct Box<B> { f: (B, " + bound + ") }"
    yield "unrelated", fixture(independent, "x: Box<Int>, y: Box<Bool>")


def fragment_cases() -> Iterator[tuple[str, str]]:
    """Exercise whole-block registration and demand-dependent receiver types."""
    tail = UNBOUND.split("\n", 1)[1]
    box = "type A = Bool;\nstruct Box<A> { n: 0..=(if all x: A { true } { 1 } else { 0 }) }\n"
    via = "struct Via<B> { n: B }\n"
    spare = "fn spare(self) -> Bool { true }"
    audit = "fn audit(self, b: Box<B>) -> Bool { true }"
    take = "impl<B> Via<B> { " + spare + " " + audit + " }\n"
    force = "fn force(b: Via<Int>) -> Bool { b.spare() }\n"
    both = box + via + take
    yield "sibling", both + force + tail
    yield "finite", both + force.replace("Via<Int>", "Via<Bool>") + tail
    yield "dormant", both + tail
    separate = take.replace(" fn audit", " }\nimpl<B> Via<B> { fn audit")
    yield "separate", box + via + separate + force + tail
    fixed = take.replace("impl<B> Via<B>", "impl Via<Int>").replace("Box<B>", "Box<Int>")
    yield "specialized", box + via + fixed + force + tail
    test = "fn audit(self) -> Bool { all _: Bool { true } }"
    yield "pending", via + take.replace(audit, test) + force + tail
    yield "single", via + "impl<B> Via<B> { " + test.replace("audit", "spare") + " }\n" + force + tail
    for name, target in (("alias", "Index"), ("builtin", "Int")):
        decl = "type Index = Int;\n" if name == "alias" else ""
        impl = decl + "impl " + target + " { " + test + " }\n"
        call = "fn force(n: Int) -> Bool { n.audit() }\n"
        yield name, impl + call + tail
        yield name + "_unused", impl + tail
    for name, body in (("concrete", spare), ("concrete_bad", test.replace("audit", "spare"))):
        decl = "struct Via { n: Int }\nimpl Via { " + body + " }\n"
        yield name, decl + force.replace("Via<Int>", "Via") + tail


def shared_cases() -> Iterator[tuple[str, str]]:
    for name, source in fragment_cases():
        yield "fragment_" + name, source
    for name, source in containment_cases():
        yield "containment_" + name, source
    for name, source in template_cases():
        yield "template_" + name, source
    for name, source in type_and_key_cases():
        yield "sweep_" + name, source

    for name, source in paired_binders():
        yield "plain_" + name, source
        yield "effect_" + name, UNBOUND.split("\n", 1)[0] + "\n" + source

    # Without an invariant the ordinary suite needs concrete atoms.
    plain = UNBOUND.split("\n", 1)[1]
    abstract = "type Node;\nfn unused() -> Bool { all x: Node { true } }\n" + plain
    yield "plain_abstract", abstract
    yield "plain_instance", abstract.replace("model m {", "model m { type Node = {a,b};")
    yield "plain_proof", (abstract.replace("impl S {", "impl S { fn same(self) -> Bool { self.n == self.n }")
                          .replace("model m {", "model m { invariants = [S::same];"))

    # These are ordinary programs. No effect-specific expression or
    # action restrictions should be imposed on the surrounding syntax.
    for name, body in (
        ("sum", "sum x in [1,2] { x } == 3"),
        ("seq", "let xs = [x for x in [1,2]]; true"),
        ("range", "all i in 0..3 { true }"),
        ("tuple", "all (a,b,c) in {(1,2,3)} { true }"),
        ("set", "let xs = {x for x: Bool}; true"),
        ("choice", "let x = choose i: Bool { true }; true"),
        ("conditional", "all x in (if true { {true} } else { {false} }) { true }"),
        ("tupletype", "all (a,b,c): (Bool,Bool,Bool) { true }"),
        ("badset", "let xs = {x for x: Int}; true"),
        ("badseq", "let xs = [x for x: Int]; true"),
        ("badsum", "sum x: Int { x } == 0"),
        ("badoption", "all x: Option<Int> { true }"),
        ("badchoice", "let x = choose i: Int { true }; true"),
        ("shadow", "all (x,y) in {(1,2)}, x in {3}, z in {x} { true }"),
        ("badnested", "all (x,y) in {(1,2)}, z in {all i in {x} { true }} { true }"),
        ("option", "all x: Option<Bool> { true }"),
    ):
        yield "plain_" + name, "fn unused() -> Bool { " + body + " }\n" + UNBOUND.split("\n", 1)[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    expected = set()
    sources = [(PREFIX + name, src) for name, src in cases()]
    sources.extend(("var7_shared_" + name, src) for name, src in shared_cases())
    for name, source in sources:
        path = FIXTURES / (name + ".spock")
        if path in expected:
            raise SystemExit(f"duplicate case {name}")
        expected.add(path)
        if args.write:
            path.write_text(source)
        elif not path.is_file() or path.read_text() != source:
            raise SystemExit(f"{path.name} differs from its generated source")
    extra = (set(FIXTURES.glob(PREFIX + "*.spock")) |
             set(FIXTURES.glob("var7_shared_*.spock"))) - expected
    if extra:
        raise SystemExit(f"stale callable cases {sorted(extra)}")
    print(f"{len(expected)} callable cases")


if __name__ == "__main__":
    main()
