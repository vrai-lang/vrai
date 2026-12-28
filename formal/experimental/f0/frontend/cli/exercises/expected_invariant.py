"""A named state argument does not change which invariant an expectation names."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def expected_invariant(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED

    text = """
struct State { n: Int }
struct Other { n: Int }
impl Other {
    fn small(s: Other) -> Bool { s.n < 2 }
}
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn small(s: State) -> Bool { s.n < 2 }
    fn idle(s: State) -> Bool { s.n == 0 }
}
model toggle {
    init = State::init;
    next = State::toggle;
    invariants = State::small;
    expect = invariant(State::small);
}
model jump { ..toggle; next = State::jump; }
"""
    source = exercise.home / "expected-invariant.spock"
    source.write_text(text)
    path = str(source)
    for model, status in [("toggle", "verified-projected"), ("jump", "refuted")]:
        ordinary = exercise.report(path, model)
        outcome = dict(kind="invariant", name="State::small") if model == "jump" else dict(kind="ok")
        assert ordinary["outcome"] == outcome and ordinary["expectation_matched"] == (model == "jump"), ordinary
        result = exercise.run(path, model, status, CONSENT, room=())
        assert result["scope"] == dict(omitted=[["expect", 3]], constraints=[], pending=[]), result
        if model == "jump":
            assert result["failure"] == dict(predicateFalse=dict(slot=0)), result
            assert result["states"] == len(ordinary["trace"]) == 2, result
    denied = exercise.run(path, "toggle", "unverified", room=())
    assert denied["reason"].startswith(CONSENT_REQUIRED), denied

    # Check the reader independently of Rust's rejection of a malformed setting.
    for name, old, new in [
        ("unlisted", "invariant(State::small)", "invariant(State::idle)"),
        ("owner", "invariant(State::small)", "invariant(Other::small)"),
        ("type", "small(s: State)", "small(s: Other)"),
    ]:
        changed = exercise.mutate(f"expected-invariant-{name}.spock", path, (old, new))
        exercise.run(changed, "toggle", "unverified", CONSENT, cwd=exercise.home, room=())
        graph = exercise.graph(changed, exercise.home)
        refused = exercise.finite(dict(graph=graph, model="toggle", consent=True, limit=4200))
        assert refused["status"] == "unverified", (name, refused)
