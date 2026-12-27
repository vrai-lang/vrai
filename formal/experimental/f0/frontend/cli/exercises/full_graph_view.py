"""A constant state view cannot hide a reachable invariant failure."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def full_graph_view(exercise: Exercise) -> None:
    from exercise import CONSENT, ROOT, SLOT

    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source = exercise.home / "full-graph-view.spock"
    source.write_text(roles.read_text() + """
impl State {
    fn constant(self) -> Int { 0 }
}
model whole { init = State::init; next = State::next; invariants = [State::ordered]; }
model bad { ..whole; invariants = [State::pending]; }
model viewed { ..whole; view = State::constant; }
model viewed_bad { ..bad; view = State::constant; }
""")
    path = str(source)
    assert exercise.report(path, "whole")["outcome"] == dict(kind="ok")
    exercise.run(path, "whole", "verified-full", room=())
    assert exercise.report(path, "bad")["outcome"] == dict(kind="invariant", name="State::pending")
    assert exercise.run(path, "bad", "refuted", room=())["failure"] == SLOT
    for model in ("viewed", "viewed_bad"):
        ordinary = exercise.report(path, model)["outcome"]
        assert ordinary["kind"] == "error" and "full state graph" in ordinary["message"], ordinary
        refused = exercise.run(path, model, "unverified", CONSENT, room=())
        assert refused["reason"] == "engine refused: " + ordinary["message"], refused
        behind = exercise.finite(dict(graph=exercise.graph(path), model=model, consent=True, limit=10000))
        assert behind["status"] == "unverified", behind
