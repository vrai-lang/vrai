"""Projected attempts explain why a temporal property was left open."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def projection_reasons(exercise: Exercise) -> None:
    """A cycle with more states than the temporal search can inspect."""
    source = "long_cycle.spock"
    exercise.place(source, """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: (self.n + 1) % 513 } }
    fn back(self) -> Bool { self.n == 0 }
    fn recurring() -> Temporal { always(eventually(State::back)) }
}
model cycle {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::recurring];
}
""")
    log = exercise.home / "cycle-attempts.jsonl"
    result = exercise.run(source, "cycle", "verified-projected", "--experimental-allow-projection",
                          room=(), cwd=exercise.home, SPOCK_SOURCE_COSTS=str(log))
    assert "reason" not in result and result["scope"]["omitted"] == [["fairness", 2], ["properties", 3]], result
    rows = [json.loads(line) for line in log.read_text().splitlines()]
    projected = [row for row in rows if row["status"] == "verified-projected"]
    assert any("513" in row["reason"] and "512" in row["reason"] and "no layered proof" in row["reason"]
               for row in projected), rows
    for row in projected:
        assert "fairness@2" in row["reason"] and "properties@3" in row["reason"], row
