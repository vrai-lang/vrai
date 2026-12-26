"""Acyclic state graphs that exceed the temporal search bound."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def temporal_quotient(exercise: Exercise) -> None:
    """Use the same proposal as the CLI for the corpus cases, then replay a smaller example."""
    from test_corpus import corpus

    missing = []
    for name, model in (("span_tree", "five_nodes"), ("span_tree_test", "four_nodes"), ("quicksort", "three_values")):
        request = exercise.sent(f"spock/specs/{name}.spock", model)
        job = exercise.home / "jobs" / f"quotient-{name}"
        job.mkdir(parents=True)
        inputs = check.stage(job, request)
        check.propose(exercise.lean, exercise.lib, job, inputs)
        plan = json.loads((job / "plan.json").read_bytes())
        scope = json.loads((job / "packet.json").read_bytes())["scope"]
        assert plan["states"] > 512, plan
        if scope["omitted"] or len(plan["holding"]) != 1:
            missing.append((name, scope["omitted"]))
            continue
        entry = json.loads((job / "temporal.json").read_bytes())["properties"][plan["holding"][0]]
        arcs = len(entry["proof"]["arcs"])
        print(name, plan["states"], "states,", arcs, "product arcs", flush=True)
        assert arcs <= 1250, (name, arcs)
    assert not missing, missing

    source = "layered_countdown.spock"
    text = """
struct State { left: Int, tag: Int }
impl State {
    action init() -> State {
        any t in 0..180 { State { left: 2, tag: t } }
    }
    action next(self) -> State {
        require self.left > 0;
        Self { ..self, left: self.left - 1 }
    }
    fn done(self) -> Bool { self.left == 0 }
    fn finish() -> Temporal { eventually(State::done) }
}
model countdown {
    init = State::init;
    next = State::next;
    properties = [State::finish];
    fairness = [weakly_fair(State::next)];
    deadlock = false;
}
"""
    exercise.place(source, text)
    full = exercise.run(source, "countdown", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    corpus["shaped"](full)
    corpus["parity"]((source, "countdown"), full, dict(outcome="safe", scope="projected", constraints="-",
                                                     exclusions="properties@2,fairness@3", states="540"))
    assert full["receipt"]["statement"] == "TemporalStatementV11.Claim", full
    assert full["temporal"]["properties"] == [
        dict(position=2, index=0, standing="selected", open=False)
    ], full

    # One terminal state breaks the property. A false engine answer must not
    # let the other 179 terminals stand in for it. A chain with too many
    # distinct heights cannot be reduced to the bounded search either.
    for name, body in [
            ("missed", text.replace("self.left == 0", "self.left == 0 && self.tag != 179")),
            ("chain", text.replace("0..180", "0..1").replace("left: 2", "left: 512"))]:
        path = f"layered_{name}.spock"
        exercise.place(path, body)
        engine = exercise.exported(path, "countdown", cwd=exercise.home)
        assert engine is not None and len(engine["certificate"]["nodes"]) > 512
        job, _ = exercise.job(f"quotient-{name}", path, "countdown", exercise.home,
                              engine=dict(engine, temporal=dict(answers=["holds"])))
        plan = json.loads((job / "plan.json").read_bytes())
        assert not plan["holding"], plan

    # Keep the valid transition graph and lie about the property. A fault on a
    # non-representative state must never be read as false or disabled.
    engine = exercise.exported(source, "countdown", cwd=exercise.home)
    assert engine is not None
    scheduled = """
    action scheduled(self) -> State {
        require self.left > 0;
        require 1 / (self.tag - 179) != 99;
        self.next()
    }
"""
    for name, body in [
            ("atom", text.replace("self.left == 0", "self.left == 0 || 1 / (self.tag - 179) == 99")),
            ("fairness", text.replace("    fn done", scheduled + "    fn done")
             .replace("weakly_fair(State::next)", "weakly_fair(State::scheduled)"))]:
        path = f"faulty_{name}.spock"
        exercise.place(path, body)
        job, _ = exercise.job(f"faulty-{name}", path, "countdown", exercise.home,
                              engine=dict(engine, temporal=dict(answers=["holds"])))
        plan = json.loads((job / "plan.json").read_bytes())
        assert plan["states"] == 540 and not plan["holding"], plan
