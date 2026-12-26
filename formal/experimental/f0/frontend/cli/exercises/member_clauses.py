"""A changing set with one membership bit per possible identifier."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


MESSAGES = """type Id = 1..=5;
struct State {
    signed: Set<Id>,
    sent: Set<Id>,
}
impl State {
    action init() -> State {
        State { signed: {}, sent: {} }
    }
    action next(self) -> State {
        any i: Id {
            State { signed: self.signed | {i}, sent: self.sent | {i} }
        }
    }
    fn authorized(self) -> Bool {
        all i in self.sent { i in self.signed }
    }
}
model log {
    init = State::init;
    next = State::next;
    invariants = [State::authorized];
}
"""


def member_clauses(exercise: Exercise) -> None:
    exercise.place("messages.spock", MESSAGES)
    large = {"large": True}
    job, inputs = exercise.job("messages", "messages.spock", "log", exercise.home, engine=large)
    cert = json.loads((job / "sym.json").read_bytes())
    # All five updates fit in one step group when unchanged members keep
    # their own clauses. Enumerating subsets required five groups.
    assert len(cert["stepParts"]) == 1, cert["stepParts"]
    check.prove(exercise.lean, exercise.lib, job, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert (result["status"], result["engine"]) == ("verified-full", "induction"), result

    broken = MESSAGES.replace("signed: self.signed | {i}", "signed: self.signed")
    exercise.place("unsigned.spock", broken)
    bad, inputs = exercise.job("unsigned", "unsigned.spock", "log", exercise.home, propose=False, engine=large)
    try:
        check.propose(exercise.lean, exercise.lib, bad, inputs)
    except check.Refusal as error:
        assert "predicate" in str(error) and "is lost" in str(error), error
        assert not (bad / "sym.json").exists()
    else:
        raise AssertionError("issued a certificate for sending an unsigned message")
