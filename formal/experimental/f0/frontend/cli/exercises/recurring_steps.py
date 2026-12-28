"""Check recurring steps against the ordinary engine and the installed source reader."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def recurring_steps(exercise: Exercise) -> None:
    from exercise import CONSENT, broken

    pilot = "ci/language_coverage/pilot.spock"
    for source, model, outcome in [(pilot, "moving", "ok"), (pilot, "missing", "property"),
                                   ("spock/specs/hour_clock.spock", "live", "ok")]:
        report = exercise.report(source, model)
        assert report["outcome"]["kind"] == outcome and not report["unchecked"], report
        status = "verified-full" if outcome == "ok" else "refuted"
        result = exercise.run(source, model, status, CONSENT, room=(), keep_receipt=True)
        assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
        assert not result.get("scope", {}).get("omitted") and result["behavior"]["fairness"], result
        if outcome == "property":
            assert result["failure"] == broken(3) and result["behavior"]["lasso"]["states"], result

    source = exercise.home / "changes.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action idle(self) -> State { self }
    action tick(self) -> State { any { self, State { n: 1 - self.n } } }
    action branch(self) -> State { any { State { n: 0 }, State { n: 1 }, State { n: 2 } } }
    fn same() -> Temporal { always(eventually(fn(s: State, t: State) { s.n == t.n })) }
    fn changes() -> Temporal { always(eventually(fn(s: State, t: State) { s.n != t.n })) }
    fn to_one() -> Temporal { always(eventually(fn(s: State, t: State) { t.n == 1 })) }
}
model strong {
    init = State::init;
    next = State::tick;
    fairness = [strongly_fair(State::tick)];
    properties = [State::changes];
}
model stationary {
    ..strong;
    next = State::idle;
    fairness = [weakly_fair(State::idle)];
    properties = [State::same];
}
model unrelated { ..strong; fairness = [weakly_fair(State::idle)]; }
model disagree {
    ..strong;
    next = State::branch;
    fairness = [weakly_fair(State::branch)];
    properties = [State::to_one];
}
""")
    # An explicit self-loop is never an eventual step, even for a true body.
    for model, kind in [("strong", "ok"), ("stationary", "property"), ("unrelated", "property"),
                        ("disagree", "property")]:
        report = exercise.report(str(source), model)
        assert report["outcome"]["kind"] == kind and not report["unchecked"], report
    exercise.run(str(source), "strong", "verified-full", room=())
    stopped = exercise.run(str(source), "stationary", "refuted", room=())
    assert stopped["failure"] == broken(3) and stopped["behavior"]["lasso"]["states"], stopped
    # A fair action other than next cannot force departure. A choice between
    # matching and nonmatching changes cannot be decided by a state predicate.
    left = exercise.run(str(source), "unrelated", "verified-projected", CONSENT, room=())
    assert ["properties", 3] in left["scope"]["omitted"], left
    exercise.run(str(source), "disagree", "unverified", room=())
