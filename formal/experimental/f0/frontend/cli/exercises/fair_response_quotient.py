"""Source-only replay of quantified responses on cyclic state graphs."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def fair_response_quotient(exercise: Exercise) -> None:
    from test_corpus import corpus

    source = "cycling.spock"
    text = """
struct State { phase: Int, n: Int }
impl State {
    action init() -> State { State { phase: 0, n: 0 } }
    action flip(self, k: Int) -> State {
        require self.phase == k;
        Self { ..self, phase: 1 - k }
    }
    action drift(self) -> State {
        Self { ..self, n: (self.n + 1) % 260 }
    }
    action next(self) -> State { any { self.flip(0), self.flip(1), self.drift() } }
    fn answers() -> Temporal {
        all k in 0..2 {
            leads_to(fn(s: State) { s.phase == k }, fn(s: State) { s.phase != k })
        }
    }
    fn returns() -> Temporal {
        all k in 0..2 { always(eventually(fn(s: State) { s.phase == k })) }
    }
}
model cycling {
    init = State::init;
    next = State::next;
    fairness = [all k in 0..2 { weakly_fair(fn(s: State) { s.flip(k) }) }];
    properties = [State::returns, State::answers];
}
"""
    exercise.place(source, text)
    full = exercise.run(source, "cycling", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    corpus["shaped"](full)
    corpus["parity"]((source, "cycling"), full, dict(outcome="safe", scope="projected", constraints="-",
                                                    exclusions="fairness@2,properties@3", states="520"))
    assert full["receipt"]["statement"] == "BehaviorStatementV11.Claim", full
    assert [p["open"] for p in full["behavior"]["properties"]] == [False, False], full
    assert len(full["behavior"]["fairness"]) == 2

    # The proposal shares node numbers, but the kernel needs an assignment
    # for each concrete trigger, even one outside the representatives.
    # Damage only the second property in the shared check.
    engine = exercise.exported(source, "cycling", cwd=exercise.home)
    assert engine is not None
    job, inputs = exercise.job("response-nodes", source, "cycling", exercise.home, engine=engine)
    plan = json.loads((job / "plan.json").read_bytes())
    assert plan["states"] == 520 and len(plan["holding"]) == 2, plan
    path = job / "temporal.json"
    evidence = json.loads(path.read_bytes())
    entry = evidence["properties"][plan["holding"][1]]
    first, second = entry["proof"]["suffixes"]
    assert len(first["nodes"]) == len(second["nodes"]) == 260
    first["nodes"].pop(1)
    path.write_text(json.dumps(evidence))
    try:
        check.prove(exercise.lean, exercise.lib, job, inputs)
    except check.Refusal as error:
        assert "Part" in str(error) and "failed" in str(error), error
        assert any("(kernel)" in log.read_text() for log in job.glob("Part*.log"))
    else:
        raise AssertionError("missing response node accepted")

    # Keep both complete response proofs, but omit a reachable successor
    # from the closure. The temporal checks alone cannot catch this.
    job, inputs = exercise.job("response-closure", source, "cycling", exercise.home, engine=engine)
    path = job / "cert.json"
    closure = json.loads(path.read_bytes())
    closure["states"].pop()
    path.write_text(json.dumps(closure))
    try:
        check.prove(exercise.lean, exercise.lib, job, inputs)
    except check.Refusal as error:
        if "Part" not in str(error) or not any("(kernel)" in log.read_text() for log in job.glob("Part*.log")):
            raise
    else:
        raise AssertionError("incomplete closure accepted alongside response proofs")

    # Only one counter value permits a fair stutter. Retain the positive
    # engine answer and all states to check that it cannot be overlooked.
    stalled = "stalled.spock"
    exercise.place(stalled, text.replace("require self.phase == k;", "require self.phase == k && self.n != 259;"))
    broken, _ = exercise.job("stalled", stalled, "cycling", exercise.home, engine=engine)
    assert not json.loads((broken / "plan.json").read_bytes())["holding"]

    # A distinct distance to the reply at each state still exceeds the cap.
    chain = "long_cycle.spock"
    exercise.place(chain, """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: (self.n + 1) % 515 } }
    fn responds() -> Temporal {
        all k in 0..2 { leads_to(fn(s: State) { s.n == k }, fn(s: State) { s.n == 0 }) }
    }
}
model long {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::responds];
}
""")
    engine = exercise.exported(chain, "long", cwd=exercise.home)
    assert engine and engine["temporal"]["answers"] == ["holds"], engine
    large, _ = exercise.job("uncompressed", chain, "long", exercise.home, engine=engine)
    plan = json.loads((large / "plan.json").read_bytes())
    assert plan["states"] == 515 and not plan["holding"], plan
