"""Check symbolic replay module batching, including kernel rejection of a tampered sub-certificate."""

from __future__ import annotations

import json
import re
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


LANES = """type Lane = 1..=5;
type Tag = 1..=3;

struct State {
    tags: Map<Lane, Set<Tag>>,
    open: Map<Lane, Bool>,
    allowed: Set<Tag>,
}

impl State {
    action init() -> State {
        State {
            tags: {l -> {} for l: Lane},
            open: {l -> true for l: Lane},
            allowed: {1, 2},
        }
    }

    action add_tag(self, l: Lane, t: Tag) -> State {
        require self.open[l] && t in self.allowed;
        State { ..self, tags: self.tags.update(l, self.tags[l] | {t}) }
    }

    action close_lane(self, l: Lane) -> State {
        require self.open[l];
        State { ..self, open: self.open.update(l, false) }
    }

    action reopen_lane(self, l: Lane) -> State {
        require !self.open[l];
        State { ..self, open: self.open.update(l, true), tags: self.tags.update(l, {}) }
    }

    action next(self) -> State {
        any l: Lane {
            any {
                any t: Tag { self.add_tag(l, t) },
                self.close_lane(l),
                self.reopen_lane(l),
            }
        }
    }

    fn only_allowed(self) -> Bool {
        self.allowed == {1, 2} && all l: Lane { self.tags[l] <= self.allowed }
    }
}

model lanes {
    init = State::init;
    next = State::next;
    invariants = [State::only_allowed];
}
"""


def raw_piece_count(cert: dict) -> int:
    return (
        len(cert["startFrameParts"])
        + sum(len(parts) for _, (_, parts) in cert["startParts"])
        + len(cert["frameParts"])
        + sum(len(parts) for _, (_, parts) in cert["ownParts"])
        + sum(len(parts) for _, (_, parts) in cert["stepParts"])
    )


def symbolic_batching(exercise: Exercise) -> None:
    exercise.place("lanes.spock", LANES)
    large = {"large": True}
    job, inputs = exercise.job("lanes_ok", "lanes.spock", "lanes", exercise.home, engine=large)
    cert = json.loads((job / "sym.json").read_bytes())
    plan = json.loads((job / "plan.json").read_bytes())
    raw = raw_piece_count(cert)
    modules, part_claims = check.symbolic(plan, cert)
    assert raw > len(part_claims) >= 1, (raw, len(part_claims), list(modules))
    check.prove(exercise.lean, exercise.lib, job, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert (result["status"], result["engine"]) == ("verified-full", "induction"), result

    # Replace the second member of a pair, then the unpaired tail, with Cert.off.
    # Both must fail in the kernel even when all preceding equations hold.
    for group in (1, -1):
        bad, evidence = exercise.job(f"lanes_tampered_{group}", "lanes.spock", "lanes", exercise.home, engine=large)
        corrupted = json.loads((bad / "sym.json").read_bytes())
        corrupted["step"][3][group][0] = [6]
        (bad / "sym.json").write_text(json.dumps(corrupted))
        try:
            check.prove(exercise.lean, exercise.lib, bad, evidence)
        except check.Refusal as error:
            assert re.fullmatch(r"Part\d+ failed", str(error)), error
            failed = str(error).removesuffix(" failed")
            log = (bad / f"{failed}.log").read_text()
            assert "(kernel)" in log, log
            assert not (bad / "Verify.olean").exists()
        else:
            raise AssertionError(f"accepted a tampered symbolic group {group}")

    # Negative control 2: a model whose action violates the invariant must not receive a symbolic certificate.
    broken = LANES.replace("require self.open[l] && t in self.allowed;", "require self.open[l];")
    exercise.place("bad_lanes.spock", broken)
    bad_model, model_inputs = exercise.job("lanes_bad", "bad_lanes.spock", "lanes", exercise.home, propose=False, engine=large)
    try:
        check.propose(exercise.lean, exercise.lib, bad_model, model_inputs)
    except check.Refusal as error:
        assert "is lost" in str(error), error
        assert not (bad_model / "sym.json").exists()
    else:
        raise AssertionError("issued a symbolic certificate for an invalid model")
