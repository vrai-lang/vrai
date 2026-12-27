"""Check fixed-width matching independently of Rust's type checks."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def fixed_literals(exercise: Exercise) -> None:
    for model in ("signed_min", "signed_max"):
        exercise.run("tools/surface/cases/fold_fixed.spock", model, "verified-full", room=())

    source = "ci/language_coverage/fixed.spock"
    unsigned = exercise.mutate("unsigned.spock", source,
                               ("(self.n - 128).to_i8()", "self.n.to_u16()"),
                               ("-128i8 =>", "0u16 =>"), ("-127i8 =>", "1u16 =>"))
    exercise.run(unsigned, "endpoints_ok", "verified-full", cwd=exercise.home, room=())
    # Bypass engine refusal. An equal mathematical value at a different type
    # must never match, and a literal outside the type must never wrap.
    for literal in ("0i16", "0u8", "65_536u16"):
        text = (exercise.home / unsigned).read_text().replace("0u16 =>", literal + " =>")
        path = exercise.home / (literal + ".spock")
        path.write_text(text)
        graph = exercise.graph(str(path))
        result = exercise.finite(dict(graph=graph, model="endpoints_ok", consent=False, limit=10000))
        assert result["status"] == "unverified", result
