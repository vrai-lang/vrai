"""Check a cyclic response without closing a sibling property."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def cyclic_response(exercise: Exercise) -> None:
    from test_corpus import corpus

    source = "cyclic_response.spock"
    exercise.place(source, """
struct State { phase: Int, tag: Int }
impl State {
    action start() -> State {
        any t in 0..180 { State { phase: 0, tag: t } }
    }
    action begin(self) -> State {
        require self.phase == 0;
        Self { ..self, phase: 1 }
    }
    action advance(self, i: Int) -> State {
        require self.tag % 2 == i && self.phase > 0;
        Self { ..self, phase: (self.phase + 1) % 3 }
    }
    action next(self) -> State {
        any { self.begin(), any i in 0..2 { self.advance(i) } }
    }
    fn response() -> Temporal {
        all i in 0..2 {
            leads_to(fn(s: State) { s.tag % 2 == i && s.phase == 1 },
                     fn(s: State) { s.phase == 0 })
        }
    }
    fn service() -> Fairness {
        [all i in 0..2 { weakly_fair(fn(s: State) { s.advance(i) }) }]
    }
}
model mixed {
    init = State::start;
    next = State::next;
    properties = [State::response, State::service];
    fairness = State::service;
}
model parked {
    ..mixed;
    fairness = [all i in 0..1 { weakly_fair(fn(s: State) { s.advance(i) }) }];
}
""")
    good, bad = [exercise.sent(source, model, cwd=exercise.home) for model in ("mixed", "parked")]
    assert good["engine"]["temporal"]["answers"] == ["holds", "holds"]
    assert bad["engine"]["temporal"]["answers"][0] == "fails"
    assert len(good["engine"]["certificate"]["nodes"]) == 540

    result = exercise.finite(good)
    assert result["status"] == "verified-projected", result
    assert [p["open"] for p in result["behavior"]["properties"]] == [False, True], result
    assert "properties" in dict(result["scope"]["omitted"]), result
    corpus["shaped"](result)
    corpus["parity"]((source, "mixed"), result)

    # Stuttering after begin on an odd tag is fair. Even a positive engine
    # answer must not let the quotient certify the response.
    lied = exercise.finite(dict(bad, engine=dict(bad["engine"], temporal=good["engine"]["temporal"])))
    assert lied["status"] == "verified-projected", lied
    assert "properties" in dict(lied["scope"]["omitted"]), lied
    assert all(p["open"] for p in lied.get("behavior", {}).get("properties", [])), lied
