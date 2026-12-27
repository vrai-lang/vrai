"""An inherited local refinement must still hold after replacing next."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def refines_setting(exercise: Exercise) -> None:
    from exercise import failing

    source = exercise.home / "refines-setting.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action flip(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn same(self) -> State { self }
}
spec toggle { init = State::init; next = State::flip; }
model follows {
    init = State::init;
    next = State::flip;
    refines = [toggle via State::same];
}
model skips { ..follows; next = State::jump; }
""")
    for model, status in [("follows", "verified-full"), ("skips", "refuted")]:
        ordinary = exercise.report(str(source), model)
        result = exercise.run(str(source), model, status, room=())
        [entry] = result["refinements"]
        assert (entry["position"], entry["index"], entry["open"]) == (2, 0, False), entry
        assert entry["map"] == ["State", "same"], entry
        if model == "follows":
            assert ordinary["outcome"] == dict(kind="ok"), ordinary
        else:
            assert ordinary["outcome"] == dict(kind="step_property", name="refines toggle via State::same"), ordinary
            assert [step["state"]["n"] for step in ordinary["trace"]] == [0, 2], ordinary
            assert result["failure"] == failing("Step", 2) and result["states"] == 2, result
