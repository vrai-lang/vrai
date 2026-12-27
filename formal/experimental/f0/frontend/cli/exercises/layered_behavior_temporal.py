"""Acyclic finite graphs above the temporal search bound under expanded fairness."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def layered_behavior_temporal(exercise: Exercise) -> None:
    """Check eventual stability, termination and fair refinement together above 512 states."""
    from test_corpus import corpus

    source = "layered_behavior_temporal.spock"
    text = """
type Role = 0..=1;

struct Spec { done: Bool }
impl Spec {
    action start() -> Spec { Spec { done: false } }
    action finish(self) -> Spec {
        require !self.done;
        Spec { done: true }
    }
}
spec goal {
    init = Spec::start;
    next = Spec::finish;
    fairness = [weakly_fair(Spec::finish)];
}

struct State { left: Int, tag: Int }
impl State {
    action init() -> State {
        any t in 0..180 { State { left: 2, tag: t } }
    }
    action advance(self, r: Role) -> State {
        require (r == 0 && self.left == 2) || (r == 1 && self.left == 1);
        Self { ..self, left: self.left - 1 }
    }
    action next(self) -> State {
        any r: Role { self.advance(r) }
    }
    fn done(self) -> Bool { self.left == 0 }
    fn settled(self) -> Bool { self.left == 0 }
    fn terminates() -> Temporal { eventually(State::done) }
    fn stabilizes() -> Temporal { eventually(always(State::settled)) }
    fn image(self) -> Spec { Spec { done: self.left == 0 } }
}

model both {
    init = State::init;
    next = State::next;
    properties = [State::terminates, State::stabilizes];
    fairness = [all r: Role { weakly_fair(fn(s: State) { s.advance(r) }) }];
    refines = [goal via State::image];
    deadlock = false;
}
"""
    exercise.place(source, text)
    full = exercise.run(source, "both", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    corpus["shaped"](full)
    corpus["parity"]((source, "both"), full, dict(
        outcome="safe", scope="projected", constraints="-",
        exclusions="properties@2,fairness@3,refines@4:goal:State::image", states="540"))
    assert full["receipt"]["statement"] == "BehaviorStatementV11.Claim", full
    assert full["behavior"]["properties"] == [
        dict(position=2, index=0, standing="selected", open=False),
        dict(position=2, index=1, standing="selected", open=False),
    ], full
    assert all(not r["open"] for r in full["refinements"]), full

    # Negative control 1: one terminal state violates the stability predicate.
    # Even a forged positive engine answer must leave stabilizes open.
    broken_stab = text.replace(
        "fn settled(self) -> Bool { self.left == 0 }",
        "fn settled(self) -> Bool { self.left == 0 && self.tag != 179 }",
    )
    path_stab = "layered_behavior_broken_stab.spock"
    exercise.place(path_stab, broken_stab)
    sent_stab = exercise.sent(path_stab, "both", cwd=exercise.home)
    assert sent_stab["engine"]["temporal"]["answers"] == ["holds", "fails"], sent_stab["engine"]
    forged_stab = dict(sent_stab, engine=dict(
        sent_stab["engine"], temporal=dict(answers=["holds", "holds"]), fair=["holds"]))
    res_stab = exercise.finite(forged_stab)
    assert res_stab["status"] == "verified-projected", res_stab
    assert [p["open"] for p in res_stab["behavior"]["properties"]] == [False, True], res_stab
    assert "properties" in dict(res_stab["scope"]["omitted"]), res_stab

    # Negative control 2: drop fairness for role 1 so states at left == 1 can
    # stutter forever. Even a forged positive engine answer must leave both
    # properties and the fair refinement open.
    unfair = text.replace(
        "all r: Role { weakly_fair(fn(s: State) { s.advance(r) }) }",
        "weakly_fair(fn(s: State) { s.advance(0) })",
    )
    path_unfair = "layered_behavior_unfair.spock"
    exercise.place(path_unfair, unfair)
    sent_unfair = exercise.sent(path_unfair, "both", cwd=exercise.home)
    assert sent_unfair["engine"]["temporal"]["answers"] == ["fails", "fails"], sent_unfair["engine"]
    assert sent_unfair["engine"]["fair"] == ["fails"], sent_unfair["engine"]
    forged_unfair = dict(sent_unfair, engine=dict(
        sent_unfair["engine"], temporal=dict(answers=["holds", "holds"]), fair=["holds"]))
    res_unfair = exercise.finite(forged_unfair)
    assert res_unfair["status"] == "verified-projected", res_unfair
    assert "behavior" not in res_unfair, res_unfair
    assert {"properties", "fairness", "refines"} <= set(dict(res_unfair["scope"]["omitted"])), res_unfair

    # Negative control 3: a fault on a non-representative state in a quotient
    # class must not be treated as false.
    faulty = text.replace(
        "fn settled(self) -> Bool { self.left == 0 }",
        "fn settled(self) -> Bool { self.left == 0 || 1 / (self.tag - 179) == 99 }",
    )
    path_fault = "layered_behavior_fault.spock"
    exercise.place(path_fault, faulty)
    sent_good = exercise.sent(source, "both", cwd=exercise.home)
    engine = sent_good["engine"]
    assert len(engine["certificate"]["nodes"]) == 540
    job, _ = exercise.job("layered-behavior-fault", path_fault, "both", exercise.home,
                          engine=dict(engine, temporal=dict(answers=["holds", "holds"]), fair=["holds"]))
    plan = json.loads((job / "plan.json").read_bytes())
    assert plan["holding"] == ["2.0"], plan

    # Negative control 4: dropping one concrete state's node row from the
    # proposed temporal proof must fail kernel replay.
    job_tamper, inputs_tamper = exercise.job("layered-behavior-tamper", source, "both",
                                             exercise.home, engine=engine)
    temporal_path = job_tamper / "temporal.json"
    temporal = json.loads(temporal_path.read_bytes())
    key = next(iter(temporal["properties"]))
    nodes = temporal["properties"][key]["proof"]["nodes"]
    assert nodes, temporal
    temporal["properties"][key]["proof"]["nodes"] = nodes[:-1]
    temporal_path.write_text(json.dumps(temporal))
    try:
        check.prove(exercise.lean, exercise.lib, job_tamper, inputs_tamper)
    except check.Refusal as error:
        assert check.UNPROVED.fullmatch(str(error)), error
    else:
        raise AssertionError("kernel accepted layered behavior proof with missing node row")
