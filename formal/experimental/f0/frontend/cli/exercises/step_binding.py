"""Check a step table on a model with thousands of initial states."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def step_binding(exercise: Exercise) -> None:
    """Require the finite proof itself. A projected induction could hide a failed replay."""
    temporal_step(exercise)
    request = exercise.sent("spock/specs/coffee_can.spock", "hundred_beans")
    result = check.attempt(exercise.lean, exercise.lib, request)
    print("many initial states", result, flush=True)
    assert result["status"] in ("verified-projected", "verified-full"), result
    assert result["engine"] == "finite", result
    assert result["step_properties"] == dict(position=4, names=["monotonic_decrease", "loop_invariant"]), result


def temporal_step(exercise: Exercise) -> None:
    """A step table with a separate temporal property must check both loads of the initial states."""
    source = "stepping.spock"
    exercise.place(source, """
struct State { n: Int }
impl State {
    action init() -> State {
        any x in 0..48 { State { n: x } }
    }
    action next(self) -> State {
        require self.n > 0;
        State { n: self.n - 1 }
    }
    fn falls(self, next: State) -> Bool { next.n < self.n }
    fn done(self) -> Bool { self.n == 0 }
    fn finish() -> Temporal { eventually(State::done) }
}
model stepping {
    init = State::init;
    next = State::next;
    deadlock = false;
    step_properties = [State::falls];
    fairness = [weakly_fair(State::next)];
    properties = [State::finish];
}
""")
    engine = exercise.exported(source, "stepping", cwd=exercise.home)
    job, inputs = exercise.job("stepping", source, "stepping", exercise.home, engine=engine)
    plan = json.loads((job / "plan.json").read_bytes())
    assert plan["holding"] and plan["route"] == "slots", plan
    (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
    check.prove(exercise.lean, exercise.lib, job, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert result["status"] == "verified-full", result
    assert result["step_properties"] == dict(position=3, names=["falls"]), result
    assert result["temporal"]["properties"] == [dict(position=5, index=0, standing="selected", open=False)], result
