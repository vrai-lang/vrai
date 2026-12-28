"""Fair target requests on closures larger than the temporal search graph."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def fair_quotient(exercise: Exercise) -> None:
    from test_corpus import corpus

    # The target sees only the exit. At stage 1 the source can turn back
    # indefinitely unless the exit is strongly fair.
    path = "fair_quotient.spock"
    exercise.place(path, """
struct Target { done: Bool }
impl Target {
    action start() -> Target { Target { done: false } }
    action finish(self) -> Target {
        require !self.done;
        Target { done: true }
    }
}
spec goal {
    init = Target::start;
    next = Target::finish;
    fairness = [weakly_fair(Target::finish)];
}

spec either {
    init = Target::start;
    next = Target::finish;
    fairness = [weakly_fair(Target::finish), strongly_fair(Target::finish)];
}
struct State { stage: Int, tag: Int }
impl State {
    action start() -> State {
        any t in 0..175 { State { stage: 0, tag: t } }
    }
    action turn(self) -> State {
        require self.stage < 2;
        Self { ..self, stage: 1 - self.stage }
    }
    action finish(self) -> State {
        require self.stage == 1;
        Self { ..self, stage: 2 }
    }
    action next(self) -> State { any { self.turn(), self.finish() } }
    fn stuck(self) -> Target { Target { done: false } }
    fn image(self) -> Target { Target { done: self.stage == 2 } }
}
model exits {
    init = State::start;
    next = State::next;
    fairness = [weakly_fair(State::next), strongly_fair(State::finish)];
    refines = [goal via State::image];
    deadlock = false;
}
model both {
    ..exits;
    refines = [goal via State::image, either via State::image];
}
model first_stuck { ..exits; refines = [goal via State::stuck, either via State::image]; }
model last_stuck { ..exits; refines = [goal via State::image, either via State::stuck]; }
model cycles {
    ..exits;
    fairness = [weakly_fair(State::next)];
}
""")
    # Two requests on the same closure have different target clauses.
    request = exercise.sent(path, "both", cwd=exercise.home)
    job = exercise.home / "jobs" / "fair-both"
    job.mkdir(parents=True)
    inputs = check.stage(job, request)
    check.propose(exercise.lean, exercise.lib, job, inputs)
    plan = json.loads((job / "plan.json").read_bytes())
    proofs = json.loads((job / "fair.json").read_bytes())["requests"]
    assert plan["fairPieces"] and len(plan["keeping"]) == 2, plan
    assert [len(proofs[k]["proof"]["graphs"]) for k in plan["keeping"]] == [1, 2], plan

    check.prove(exercise.lean, exercise.lib, job, inputs)
    both = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert both["status"] == "verified-full" and both["receipt"]["statement"] == "FairRefineStatementV11.Claim", both
    assert [r["open"] for r in both["refinements"]] == [False, False], both

    # The same closure and two positive engine answers. A constant image
    # never takes Target::finish. Only its own request must stay open.
    assert request["engine"]["fair"] == ["holds", "holds"]
    for model, expected in (("first_stuck", [True, False]), ("last_stuck", [False, True])):
        mixed = exercise.finite(dict(request, model=model))
        assert mixed["status"] == "verified-projected" and "refines" in dict(mixed["scope"]["omitted"]), mixed
        assert [r["open"] for r in mixed["refinements"]] == expected, mixed

    good, bad = [exercise.sent(path, model, cwd=exercise.home) for model in ("exits", "cycles")]
    for request, word in [(good, "holds"), (bad, "fails")]:
        engine = request["engine"]
        assert engine["fair"] == [word], engine.keys()
        assert len(engine["certificate"]["nodes"]) == 525
    proved = exercise.finite(good)
    assert proved["status"] == "verified-full", proved
    assert proved["receipt"]["statement"] == "FairRefineStatementV11.Claim"
    corpus["shaped"](proved)
    corpus["parity"]((path, "exits"), proved)
    # Even a forged positive engine answer must leave the target open.
    lied = exercise.finite(dict(bad, engine=dict(bad["engine"], fair=["holds"])))
    assert lied["status"] == "verified-projected", lied
    assert "refines" in dict(lied["scope"]["omitted"]), lied
