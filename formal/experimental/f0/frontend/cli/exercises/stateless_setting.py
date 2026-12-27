"""A model with an inherited singleton assumption and no transitions."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def stateless_setting(exercise: Exercise) -> None:
    source = exercise.home / "stateless-setting.spock"
    source.write_text("""
const COUNT: Int;
fn positive() -> Bool { COUNT > 0 }
model one { const COUNT = 1; assumptions = positive; }
model zero { ..one; const COUNT = 0; }
""")
    for model, status in [("one", "assumptions-checked"), ("zero", "assumptions-refuted")]:
        ordinary = exercise.report(str(source), model)
        result = exercise.run(str(source), model, status, room=())
        assert [a["name"] for a in result["assumptions"]] == ["positive"] and not result["omitted"], result
        if model == "one":
            assert ordinary["outcome"] == dict(kind="ok") and "failure" not in result, result
        else:
            assert ordinary["outcome"] == dict(kind="assumption", name="positive"), ordinary
            assert result["failure"] == {"false": 0}, result
