"""Layered temporal replay with a family of fairness clauses."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def layered_behavior(exercise: Exercise) -> None:
    from test_corpus import corpus

    source = "layered_behavior.spock"
    exercise.place(source, """
struct Target { done: Bool }
impl Target {
    action start() -> Target { Target { done: false } }
    action finish(self) -> Target { require !self.done; Target { done: true } }
}
spec goal {
    init = Target::start;
    next = Target::finish;
    fairness = [weakly_fair(Target::finish)];
}

struct State { left: Int, tag: Int }
impl State {
    action start() -> State {
        any t in 0..180 { State { left: 2, tag: t } }
    }
    action next(self) -> State {
        require self.left > 0;
        Self { ..self, left: self.left - 1 }
    }
    action tick(self, i: Int) -> State {
        require self.tag % 2 == i;
        self.next()
    }
    fn done(self) -> Bool { self.left == 0 }
    fn image(self) -> Target { Target { done: self.left == 0 } }
    fn finish() -> Temporal { eventually(State::done) }
    fn stable() -> Temporal { eventually(always(State::done)) }
    fn always_done() -> Temporal { always(State::done) }
}
model down {
    init = State::start;
    next = State::next;
    properties = [State::finish];
    fairness = [all i in 0..2 {
        weakly_fair(fn(s: State) { s.tick(i) })
    }];
    deadlock = false;
}
model mixed {
    ..down;
    properties = [State::finish, State::stable];
}
model partial_mixed {
    ..down;
    properties = [State::finish, State::always_done];
}
model both {
    ..down;
    refines = [goal via State::image];
}
model both_partial {
    ..both;
    properties = [State::always_done];
}
model parked {
    ..down;
    fairness = [all i in 0..1 {
        weakly_fair(fn(s: State) { s.tick(i) })
    }];
}
""")
    good, bad = [exercise.sent(source, model, cwd=exercise.home) for model in ("down", "parked")]
    for request, word in [(good, "holds"), (bad, "fails")]:
        engine = request["engine"]
        assert engine["temporal"]["answers"] == [word], engine["temporal"]
        assert len(engine["certificate"]["nodes"]) == 540
    proved = exercise.finite(good)
    assert proved["status"] == "verified-full", proved
    assert proved["receipt"]["statement"] == "BehaviorStatementV11.Claim", proved
    corpus["shaped"](proved)
    corpus["parity"]((source, "down"), proved)

    # Both eventually and eventual stability hold together on the layered graph.
    mixed = exercise.sent(source, "mixed", cwd=exercise.home)
    assert mixed["engine"]["temporal"]["answers"] == ["holds", "holds"]
    full_mixed = exercise.finite(mixed)
    assert full_mixed["status"] == "verified-full", full_mixed
    assert [p["open"] for p in full_mixed["behavior"]["properties"]] == [False, False], full_mixed

    # Success for one occurrence does not establish another, even with
    # the same predicate and two affirmative answers from Spock.
    partial_req = exercise.sent(source, "partial_mixed", cwd=exercise.home)
    assert partial_req["engine"]["temporal"]["answers"] == ["holds", "fails"]
    forged_mixed = dict(partial_req, engine=dict(partial_req["engine"], temporal=dict(answers=["holds", "holds"])))
    partial = exercise.finite(forged_mixed)
    assert partial["status"] == "verified-projected", partial
    assert [p["open"] for p in partial["behavior"]["properties"]] == [False, True], partial
    assert "properties" in dict(partial["scope"]["omitted"]), partial

    # For odd tags the sole fair action is disabled. A stuttering run can stay there forever.
    lied = exercise.finite(dict(bad, engine=dict(bad["engine"], temporal=dict(answers=["holds"]))))
    assert lied["status"] == "verified-projected", lied
    assert "properties" in dict(lied["scope"]["omitted"]), lied

    # Both the fair request and the layered property prove together.
    both = exercise.sent(source, "both", cwd=exercise.home)
    assert both["engine"]["fair"] == ["holds"], both["engine"]
    assert both["engine"]["temporal"]["answers"] == ["holds"], both["engine"]
    full_both = exercise.finite(both)
    assert full_both["status"] == "verified-full", full_both
    assert [r["open"] for r in full_both["refinements"]] == [False], full_both
    assert [p["open"] for p in full_both["behavior"]["properties"]] == [False], full_both

    # If the temporal property fails even with a forged answer, the fair request still proves.
    both_partial = exercise.sent(source, "both_partial", cwd=exercise.home)
    assert both_partial["engine"]["fair"] == ["holds"], both_partial["engine"]
    assert both_partial["engine"]["temporal"]["answers"] == ["fails"], both_partial["engine"]
    forged_both = dict(both_partial, engine=dict(
        both_partial["engine"], temporal=dict(answers=["holds"]), fair=["holds"]))
    first = exercise.finite(forged_both)
    assert first["status"] == "verified-projected", first
    assert [r["open"] for r in first["refinements"]] == [False], first
    assert [p["open"] for p in first["behavior"]["properties"]] == [True], first
