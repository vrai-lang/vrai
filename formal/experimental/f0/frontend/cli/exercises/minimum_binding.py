"""Replay a minimum over symbolic deadlines and challenge the proof with an unsafe update."""

from __future__ import annotations

import shutil
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


TIMERS = """type Timer = 1..=8;

struct State { ticks: Map<Timer, Int> }

impl State {
    action init() -> State {
        State { ticks: {i -> i for i: Timer} }
    }

    action advance(self) -> State {
        let delay = {self.ticks[i] for i: Timer}.min();
        State { ticks: {i -> self.ticks[i] - delay for i: Timer} }
    }

    action next(self) -> State { any { self, self.advance() } }

    fn bounded(self) -> Bool {
        all i: Timer { 0 <= self.ticks[i] && self.ticks[i] <= 8 }
    }
}

model timers {
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
}
"""


def minimum_binding(exercise: Exercise) -> None:
    # Check the declared invariant directly, including states where several timers expire together.
    exercise.place("timers.spock", TIMERS)
    large = {"large": True}
    good, inputs = exercise.job("timers", "timers.spock", "timers", exercise.home, engine=large)
    check.prove(exercise.lean, exercise.lib, good, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, good, inputs)
    assert (result["status"], result["engine"]) == ("verified-full", "induction"), result

    # The first timer to expire goes negative. Reuse the certificate against the changed action.
    exercise.place("late.spock", TIMERS.replace("- delay", "- delay - 1"))
    late, inputs = exercise.job("late", "late.spock", "timers", exercise.home, propose=False, engine=large)
    for file in ("plan.json", "packet.json", "sym.json", "costs.jsonl"):
        shutil.copyfile(good / file, late / file)
    try:
        check.prove(exercise.lean, exercise.lib, late, inputs)
    except check.Refusal as error:
        part = str(error).removesuffix(" failed")
        assert "stepRun" in (late / f"{part}.lean").read_text(), error
        assert "(kernel)" in (late / f"{part}.log").read_text(), error
        assert not (late / "Verify.olean").exists()
    else:
        raise AssertionError("accepted the same proof for a negative timer")
