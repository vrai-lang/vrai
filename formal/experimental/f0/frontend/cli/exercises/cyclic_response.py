"""Check a cyclic response without closing a sibling property."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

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
    action loop(self) -> State {
        any { self.next(), { require self.phase == 2; Self { ..self, phase: 1 } } }
    }
    fn step() -> Temporal { always(fn(s: State, next: State) { next.phase >= 0 }) }
    fn starts_idle() -> Temporal { eventually(fn(s: State) { s.phase == 0 }) }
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
    properties = [State::response, State::step];
    fairness = State::service;
}
model cycle {
    ..mixed;
    next = State::loop;
    properties = [State::response, State::step, State::starts_idle];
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
    assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
    assert [p["open"] for p in result["behavior"]["properties"]] == [False, True], result
    assert "properties" in dict(result["scope"]["omitted"]), result
    assert "unsupported" in result["behavior"]["properties"][1]["standing"], result
    job, inputs = exercise.job("cyclic-mixed", source, "mixed", exercise.home, engine=good["engine"])
    plan = json.loads((job / "plan.json").read_bytes())
    assert plan["layeredBehavior"] is True, plan
    corpus["shaped"](result)
    corpus["parity"]((source, "mixed"), result)

    # The product is intact but the shared pass still needs a way from every state.
    path = job / "temporal.json"
    evidence = json.loads(path.read_bytes())
    evidence["properties"][plan["holding"][0]]["proof"]["ways"].pop()
    path.write_text(json.dumps(evidence))
    try:
        check.prove(exercise.lean, exercise.lib, job, inputs)
    except check.Refusal as error:
        assert "Part" in str(error) and "failed" in str(error), error
        assert any("(kernel)" in log.read_text() for log in job.glob("Part*.log"))
    else:
        raise AssertionError("missing layered way accepted")

    # Stuttering after begin on an odd tag is fair. Even a positive engine
    # answer must not let the quotient certify the response.
    lied = exercise.finite(dict(bad, engine=dict(bad["engine"], temporal=good["engine"]["temporal"])))
    assert lied["status"] == "verified-projected", lied
    assert "properties" in dict(lied["scope"]["omitted"]), lied
    assert all(p["open"] for p in lied.get("behavior", {}).get("properties", [])), lied

    # Taking advance from 1 to 2 and looping back to 1 is fair, but never
    # reaches 0. A true sibling still gets a layered proof on this graph.
    cycle = exercise.sent(source, "cycle", cwd=exercise.home)
    engine = cycle["engine"]
    assert engine["temporal"]["answers"] == ["fails", "holds", "holds"], engine
    forged = dict(engine, temporal=dict(answers=["holds", "holds", "holds"]))
    partial = exercise.finite(dict(cycle, engine=forged))
    assert partial["status"] == "verified-projected", partial
    assert [p["open"] for p in partial["behavior"]["properties"]] == [True, True, False], partial
    job, _ = exercise.job("cyclic-loop", source, "cycle", exercise.home, engine=forged)
    plan = json.loads((job / "plan.json").read_bytes())
    assert plan["layeredBehavior"] is True, plan
