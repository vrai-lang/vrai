"""Compare observable receiver types and refusals before the engine's CLI precheck."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


MODEL = """
impl Nat { fn to_nat(self) -> Int { 0 } }
impl Int { fn tag(self) -> Int { 1 } }
struct S { s: Set<Nat>, xs: Seq<Nat>, edges: Set<(Nat, Int)>, r: 0..=2, i: Int }
impl S {
    action init() -> S { S { s: {1}, xs: [1], edges: {(1, 2)}, r: 1, i: 5 } }
    action next(self) -> S { self }
    fn ok(self) -> Bool { BODY }
}
model m { init = S::init; next = S::next; invariants = [S::ok]; }
"""

# Spock refuses a `None` or a `Some` whose type nothing decides. Each comes with the same source where a
# type is written, which has to keep its proof.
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
}


def sibling_types(exercise: Exercise) -> None:
    failures = []

    def expect(body: str, status: str, rust: str = "", lean: str = "") -> None:
        path = exercise.home / "sibling_types.spock"
        path.write_text(MODEL.replace("BODY", body))
        outcome = exercise.report(str(path), "m")["outcome"]
        if rust:
            assert outcome["kind"] == "error" and rust in outcome["message"], (body, outcome)
        elif status == "refuted":
            assert outcome == {"kind": "invariant", "name": "S::ok"}, (body, outcome)
        else:
            assert outcome == {"kind": "ok"}, (body, outcome)

        # No lowered IR, engine result or witness can supply the answer here.
        result = exercise.finite(dict(graph=exercise.graph(str(path)), model="m", consent=False, limit=10000))
        # The range check on r is slot 0. Only S::ok can fail at slot 1.
        if (result["status"] != status or (lean and lean not in result.get("reason", ""))
                or (status == "refuted" and result.get("failure") != {"predicateFalse": {"slot": 1}})
                or ("receipt" in result) != (status != "unverified")):
            failures.append((body, status, lean, result))

    # Only Nat dispatches to the declared method. Int's built-in returns 1.
    for expr, value in (
        ("(self.s - {-1}).min()", 0),
        ("(self.s & {1, -1}).min()", 0),
        ("(self.s | {}).min()", 1),
        ("(self.xs ++ [])[0]", 1),
        ("(if true { self.s } else { {} }).min()", 1),
        ("(if false { {} } else { self.s }).min()", 1),
        ("(match true { true => self.xs, false => [] })[0]", 1),
        ("[self.s, {}][0].min()", 1),
        ("self.edges.reachable(1).min()", 0),
        ("self.edges.reachable({1}).min()", 0),
    ):
        expect(f"{expr}.to_nat() == {1 - value}", "refuted")
        expect(f"{expr}.to_nat() == {value}", "verified-full")
    expect("({} | self.s).min().to_nat() == 0 && ([] ++ self.xs)[0].to_nat() == 0", "verified-full")
    expect("let kept = {Some(self.s.min())} - {Some(-1)}; all v in kept { v.unwrap_or(0).to_nat() == 1 }",
           "verified-full")
    expect("self.edges.reachable({}).is_empty()", "verified-full")

    # An unsuffixed integer can borrow a binary operand's width, but
    # supplies its own type as the first item or branch.
    for expr, why in (
        ("[0, 1u8][0] == 0u8", "element types"),
        ("0u8 in {0, 1u8}", "element types"),
        ("{0 -> 1, 1u8 -> 2}[0u8] == 1", "element types"),
        ("(if false { 0 } else { 1u8 }) == 1u8", "branch types"),
        ("(if false { 0 } else if false { 1 } else { 2u8 }) == 2u8", "branch types"),
        ("(match false { true => 0, false => 1u8 }) == 1u8", "branch types"),
    ):
        expect(expr, "unverified", "expected `Int`, found `u8`", why)
    expect("0 == [0u8, 1][0] && 1 in {0u8, 1} && (if false { 0u8 } else { 1 }) == 1u8", "verified-full")

    expect("let m = {1 -> None, 2 -> Some(1)}; m[1].is_none()", "unverified", "None needs a type",
           "None without an expected type")
    expect("let m = {2 -> Some(1), 1 -> None}; m[1].is_none()", "verified-full")
    expect("let m: Map<Int, Option<Int>> = {1 -> None, 2 -> Some(1)}; m[1].is_none()", "verified-full")
    for expr in ("[].push(1)[0] == 1", "[].len() == 0", "[].is_empty()",
                 "{}.len() == 0", "{}.is_empty()", "{}.subsets().len() == 1"):
        kind = "sequence" if expr.startswith("[") else "set"
        expect(expr, "unverified", f"empty {kind}", f"empty {kind}")
    expect("let xs: Seq<Int> = []; let s: Set<Int> = {}; xs.push(1)[0] == 1 && s.subsets().len() == 1",
           "verified-full")

    for expr in ("[self.r, self.i][0]", "(match true { true => self.r, false => self.i })"):
        expect(f"{expr}.tag() == 1", "unverified", "`0..=2` has no method tag", "method")
    expect("[self.i, self.r][0].tag() == 1 && (if true { self.r } else { self.i }).tag() == 1",
           "verified-full")
    for loose, typed in UNDECIDED.values():
        expect(loose, "unverified", "needs a type")
        expect(typed, "verified-full")
    assert not failures, failures
