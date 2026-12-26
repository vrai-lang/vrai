"""Prove a returned map from the source invariant and reject a fault with the same proof."""

from __future__ import annotations

import shutil
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


BANK = """type Channel = 1..=16;

struct State { switches: Map<Channel, Bool> }

impl State {
    action init() -> State {
        let switches = one_of(maps({ i for i: Channel }, {false, true}));
        State { switches }
    }

    action next(self) -> State {
        State { switches: { i -> !self.switches[i] for i in self.switches.keys() } }
    }

    fn complete(self) -> Bool { self.switches.keys().len() == 16 }
}

model bank {
    init = State::init;
    next = State::next;
    invariants = [State::complete];
}
"""


def tabulated_return(exercise: Exercise) -> None:
    # 65,536 initial states. The declared invariant holds independently of every switch setting.
    exercise.place("switches.spock", BANK)
    large = {"large": True}
    good, inputs = exercise.job("switches", "switches.spock", "bank", exercise.home, engine=large)
    check.prove(exercise.lean, exercise.lib, good, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, good, inputs)
    assert (result["status"], result["engine"]) == ("verified-full", "induction"), result

    # Keep the empty path for non-deadlock. A direct return still needs a fault-free step.
    bad = BANK.replace("!self.switches[i]", "if self.switches[i] { 1 / (i - 3) == 0 } else { true }")
    exercise.place("faulty_switches.spock", bad)
    changed, inputs = exercise.job("switch-fault", "faulty_switches.spock", "bank", exercise.home,
                                   propose=False, engine=large)
    for file in ("plan.json", "packet.json", "sym.json", "costs.jsonl"):
        shutil.copyfile(good / file, changed / file)
    try:
        check.prove(exercise.lean, exercise.lib, changed, inputs)
    except check.Refusal as error:
        part = str(error).removesuffix(" failed")
        assert "stepRun" in (changed / f"{part}.lean").read_text(), error
        assert "(kernel)" in (changed / f"{part}.log").read_text(), error
        assert not (changed / "Verify.olean").exists()
    else:
        raise AssertionError("a division by zero in a returned map was accepted")
