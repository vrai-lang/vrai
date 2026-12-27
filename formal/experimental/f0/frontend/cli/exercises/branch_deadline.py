"""A late trigger starts a bounded response whose goal is itself bounded branching time."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def branch_deadline(exercise: Exercise) -> None:
    from exercise import CONSENT, broken, recalled

    source = "nested_branch_deadline.spock"
    exercise.place(source, """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action direct(self) -> State { State { n: (self.n + 1) % 5 } }
    action detour(self) -> State {
        if self.n == 2 { State { n: 5 } }
        else if self.n == 5 { State { n: 3 } }
        else { self.direct() }
    }
    action split(self) -> State { any { self.direct(), self.detour() } }
    fn request(self) -> Bool { self.n == 2 }
    fn answer(self) -> Bool { self.n == 4 }
    fn reply() -> Temporal { within(1) { leads_to(State::request, possibly(State::answer)) } }
}
model just_in_time {
    init = State::init;
    next = State::direct;
    properties = [State::reply];
}
model too_late { ..just_in_time; next = State::detour; }
model one_late_path { ..just_in_time; next = State::split; }
""")
    # The first request is already beyond the bound. At 3 the answer is one change away.
    # At 5 it takes two. Even with the direct alternative, the path through 5 is late.
    def check(model: str, holds: bool) -> dict:
        report = exercise.report(str(exercise.home / source), model)
        want = {"kind": "ok"} if holds else {"kind": "property", "name": "State::reply"}
        assert report["outcome"] == want and not report["unchecked"], report
        found = exercise.run(source, model, "verified-full" if holds else "refuted", CONSENT,
                             cwd=exercise.home, room=(), keep_receipt=True)
        receipt, branch = found["receipt"], found["branching"]
        assert receipt["statement"] == "BranchStatementV11.Claim" and receipt["request"] == branch["request"], found
        assert found["engine"] == "finite" and recalled(found) == ["branching"], found
        assert branch["properties"][0]["position"] == 2, found
        if holds:
            assert "scope" not in found, found
        else:
            assert found["failure"] == broken(2) and found["scope"] == dict(omitted=[], constraints=[], pending=[]), found
            assert branch["failing"] == {"path": [{"n": 0}, {"n": 1}, {"n": 2}]}, found
        return found

    good = check("just_in_time", True)
    check("too_late", False)
    check("one_late_path", False)
    exercise.tampered("direct proof for detour", f"result = {good!r}", "stale receipt",
                      source, "too_late", cwd=exercise.home)
