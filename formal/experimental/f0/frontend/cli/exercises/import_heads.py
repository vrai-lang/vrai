"""Compare ordinary lowering with Lean directly, before the CLI can mask a disagreement."""
from __future__ import annotations

from typing import TYPE_CHECKING

from ordinary import ROUTES, Comparison, entry

if TYPE_CHECKING:
    from exercise import Exercise

NAMESPACES = {
    **{ty: (f"fn from_int(x: Int) -> {ty} {{ 1.0{ty} }}", f"{ty}::from_int(0) == 1.0{ty}")
       for ty in ("f8", "f16", "f32")},
    "f64": ("fn from_int(x: Int) -> f64 { 99.0 }", "f64::from_int(0) == 99.0"),
    "Char": ("fn from_code(x: Int) -> Option<Char> { None }", "Char::from_code(65).is_none()"),
    "String": ('fn from_chars(xs: Seq<Char>) -> String { "hijack" }', "String::from_chars(['a']) == \"hijack\""),
}
STATE = """struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { self.n == 0 }
    fn bad(self) -> Bool { self.n == 1 }
}
"""
MODEL = "model m { init = State::init; next = State::next; properties = [prop]; }"


def import_heads(exercise: Exercise) -> None:
    both = Comparison(exercise, "import_heads")
    for route in ROUTES:
        for name, (lib, predicate) in NAMESPACES.items():
            label = f"{name}_{route}"
            source = both.place(label, {"lib": lib}, entry(f"use lib as {name};\n", [predicate], route))
            # The first two linkers cannot read the float return type.
            refused = name in ("f8", "f16", "f32", "f64") and route != "imports"
            both.expect(label, source, "holds", "ok", "unverified" if refused else "verified-full")
            both.expect(label, source, "fails", "invariant", "unverified" if refused else "refuted")
        label = f"Rational_{route}"
        source = both.place(label, {"lib": "fn dummy() -> Int { 1 }"},
                            entry("use lib as Rational;\n", ["Rational::new(1, 2) == Rational::new(2, 4)"], route))
        both.expect(label, source, "holds", "refused", "unverified")

        formulas(both, route)
    both.finish()


def formulas(both: Comparison, route: str) -> None:
    exercise = both.exercise
    extra, _ = ROUTES[route]
    for name in ("possibly", "once", "historically", "ordinary", "almost_surely"):
        for renamed in (False, True):
            # Spock permits a nullary formula with a probability operator's name.
            if renamed and name == "almost_surely":
                continue
            operator = name not in ("ordinary", "almost_surely")
            declared = "helper" if renamed else name
            selected = f"helper as {name}" if renamed else name
            main = f"use lib::{{State, {selected}}};\n{extra}fn prop() -> Temporal {{ {name}() }}\n{MODEL}"
            for answer, pred in (("holds", "ok"), ("fails", "bad")):
                label = f"{route}_{declared}_{name}_{answer}"
                lib = STATE + f"fn {declared}() -> Temporal {{ always(State::{pred}) }}\n"
                source = both.place(label, {"lib": lib}, main)
                outcome = exercise.engine_outcome(source, "m")
                want = "error" if operator else ("ok" if answer == "holds" else "invariant")
                if outcome["kind"] != want:
                    raise AssertionError((label, want, outcome))
                if operator and name + " takes one" not in outcome["message"]:
                    raise AssertionError((label, outcome))
                graph = exercise.graph(source, exercise.home)
                engine = {"certificate": {"constrained": False, "nodes": [{"Struct": [0, [{"Int": 0}]]}]},
                          "temporal": {"answers": [answer]}}
                for consent in (False, True):
                    result = exercise.finite(dict(graph=graph, model="m", consent=consent, limit=4200,
                                                   engine=None if consent else engine))
                    expected = "verified-full" if answer == "holds" else "refuted"
                    if consent:
                        expected = "verified-projected"
                    if operator:
                        expected = "unverified"
                    reason = result.get("reason", "")
                    print(label, consent, result["status"], reason, flush=True)
                    if result["status"] != expected or operator and not reason.startswith("unsupported source: "):
                        both.wrong.append(f"{label} consent={consent}: expected {expected}, got {result}")
