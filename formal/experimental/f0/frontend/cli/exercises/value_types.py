"""A written type does not replace the type of the value, also past the states that the engine compares."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def value_types(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/value_types.spock"
    for model in ("scalar", "elements"):
        # The first bad state is the 140,001st, so no short trace could show a wrong verdict.
        assert exercise.report(source, model)["outcome"] == {"kind": "invariant", "name": f"State::{model}"}
        exercise.run(source, model, "unverified", room=())
        assert exercise.report(source, f"{model}_kept")["outcome"] == {"kind": "ok"}
        exercise.run(source, f"{model}_kept", "verified-full", room=())
