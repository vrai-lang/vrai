"""Check one assertion with many local cases and a shared set of allowed labels."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


LABELS = """type Row = 1..=4;
type Label = 1..=3;

struct State {
    labels: Map<Row, Set<Label>>,
    allowed: Set<Label>,
    extra: Set<Label>,
}

impl State {
    action init() -> State {
        State {
            labels: {r -> {} for r: Row},
            allowed: {1},
            extra: {2},
        }
    }

    action next(self) -> State {
        any r: Row {
            State { ..self, labels: self.labels.update(r, self.allowed | self.extra) }
        }
    }

    fn permitted(self) -> Bool {
        all r: Row { self.labels[r] <= self.allowed | self.extra }
    }
}

model board {
    init = State::init;
    next = State::next;
    invariants = [State::permitted];
}
"""


def shared_cases(exercise: Exercise) -> None:
    exercise.place("labels.spock", LABELS)
    large = {"large": True}
    job, inputs = exercise.job("labels", "labels.spock", "board", exercise.home, engine=large)
    cert = json.loads((job / "sym.json").read_bytes())
    # Allow one group per possible shared set and one for the other duties.
    # Splitting row by row instead took 58 groups for these four rows.
    assert len(cert["ownParts"]) <= 2**3 + 1, cert["ownParts"]
    check.prove(exercise.lean, exercise.lib, job, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert (result["status"], result["engine"]) == ("verified-full", "induction"), result

    # Label 3 is outside both sets at the start.
    broken = LABELS.replace("update(r, self.allowed | self.extra)", "update(r, {3})")
    exercise.place("bad_labels.spock", broken)
    bad, inputs = exercise.job("bad_labels", "bad_labels.spock", "board", exercise.home, propose=False, engine=large)
    try:
        check.propose(exercise.lean, exercise.lib, bad, inputs)
    except check.Refusal as error:
        assert "predicate" in str(error) and "is lost" in str(error), error
        assert not (bad / "sym.json").exists()
    else:
        raise AssertionError("issued a certificate for a disallowed label")
