"""Check fixed-width matching independently of Rust's type checks."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


MATCH = """struct State {{ ready: Bool }}
impl State {{
    action init() -> State {{ State {{ ready: true }} }}
    action next(self) -> State {{ self }}
    fn matches(self) -> Bool {{ match {expr} {{ {pattern} => true, _ => false }} }}
}}
model m {{ init = State::init; next = State::next; invariants = [State::matches]; }}
"""


def fixed_literals(exercise: Exercise) -> None:
    def refused(path: str, model: str, reason: str) -> None:
        graph = exercise.graph(path)
        result = exercise.finite(dict(graph=graph, model=model, consent=False, limit=10000))
        assert result["status"] == "unverified" and reason in result["reason"], (path, result)

    fold = "tools/surface/cases/fold_fixed.spock"
    for model in ("signed_min", "signed_max"):
        exercise.run(fold, model, "verified-full", room=())
    assert exercise.report(fold, "signed_overflow")["outcome"]["kind"] == "error"
    refused(fold, "signed_overflow", "stop: init faults")

    # A separator must have a digit on each side in both positions.
    for literal in ("-1_2_8i8", "1_0u8"):
        path = exercise.home / f"valid-{literal}.spock"
        path.write_text(MATCH.format(expr=literal, pattern=literal))
        exercise.run(str(path), "m", "verified-full", room=())
    for literal in ("1_i8", "-128_i8", "1__2i8", "-1__28i8", "0_u8", "1__0u8", "1_u64", "1__0u64"):
        plain = literal.replace("_", "")
        for expr, pattern in ((literal, plain), (plain, literal)):
            path = exercise.home / f"match-{expr}-{pattern}.spock"
            path.write_text(MATCH.format(expr=expr, pattern=pattern))
            assert exercise.report(str(path), "m")["outcome"]["kind"] == "error", path
            refused(str(path), "m", "gap: literal")

    source = "ci/language_coverage/fixed.spock"
    unsigned = exercise.mutate("unsigned.spock", source,
                               ("(self.n - 128).to_i8()", "self.n.to_u16()"),
                               ("-128i8 =>", "0u16 =>"), ("-127i8 =>", "1u16 =>"))
    exercise.run(unsigned, "endpoints_ok", "verified-full", cwd=exercise.home, room=())
    # An equal mathematical value at a different type must never match,
    # and a literal outside the type must never wrap.
    for literal, reason in (("0i16", "gap: pattern type"), ("0u8", "gap: pattern type"),
                            ("65_536u16", "gap: literal")):
        text = (exercise.home / unsigned).read_text().replace("0u16 =>", literal + " =>")
        path = exercise.home / (literal + ".spock")
        path.write_text(text)
        refused(str(path), "endpoints_ok", reason)

    # An unsuffixed integer takes its width from the matched value.
    for name, value, low, high, outside in (
        ("signed", "(self.n - 128).to_i8()", "-128", "-127", "-129"),
        ("unsigned", "self.n.to_u16()", "0", "1", "65536"),
    ):
        path = exercise.mutate(f"inferred_{name}.spock", source,
                               ("(self.n - 128).to_i8()", value),
                               ("-128i8 =>", f"{low} =>"), ("-127i8 =>", f"{high} =>"))
        for model, outcome, status in (("endpoints_ok", "ok", "verified-full"),
                                       ("endpoints_bad", "invariant", "refuted")):
            full = str(exercise.home / path)
            assert exercise.report(full, model)["outcome"]["kind"] == outcome
            result = exercise.run(full, model, status, room=())
            if status == "refuted":
                assert result["failure"] == {"predicateFalse": {"slot": 0}} and result["states"] == 2, result

        invalid = exercise.home / f"outside_{name}.spock"
        invalid.write_text((exercise.home / path).read_text().replace(f"{low} =>", f"{outside} =>"))
        assert exercise.report(str(invalid), "endpoints_ok")["outcome"]["kind"] == "error"
        refused(str(invalid), "endpoints_ok", "gap: literal")
