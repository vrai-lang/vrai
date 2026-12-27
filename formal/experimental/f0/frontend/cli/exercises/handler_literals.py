"""Explicitly returning every field must preserve handler ownership."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def handler_literals(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    source = "formal/experimental/f0/frontend/cli/type_instance.spock"
    update = "State { ..self, counter, seen }"
    text = exercise.home / "handler-literals.spock"

    original = (ROOT / source).read_text()
    assert original.count(update) == 2
    text.write_text(original.replace(update, "State { seen, counter }"))
    for model, status, kind in [("unit_tick", "verified-full", "ok"), ("double_tick", "refuted", "invariant")]:
        ordinary = exercise.report(str(text), model)
        assert ordinary["outcome"]["kind"] == kind, ordinary
        result = exercise.run(str(text), model, status, room=())
        assert result["handlers"] == [dict(position=0, effect="Counter", handler="Cell")], result
        if kind == "invariant":
            assert ordinary["outcome"]["name"] == "State::small", ordinary
            assert result["failure"] == SLOT and result["states"] == len(ordinary["trace"]) == 2, result
