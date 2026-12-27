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
    fn in_range(self, next: State) -> Bool { next.n >= 0 }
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
    step_properties = [State::in_range];
}
"""
    exercise.place(source, text)
    full = exercise.run(source, "cycling", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    corpus["shaped"](full)
    corpus["parity"]((source, "cycling"), full, dict(outcome="safe", scope="projected", constraints="-",
                                                    exclusions="fairness@2,properties@3,step_properties@4", states="520"))
    assert full["step_properties"] == dict(position=4, names=["in_range"]), full
    assert full["receipt"]["statement"] == "BehaviorStatementV11.Claim", full
    assert [p["open"] for p in full["behavior"]["properties"]] == [False, False], full
    assert len(full["behavior"]["fairness"]) == 2

    engine = exercise.exported(source, "cycling", cwd=exercise.home)
    assert engine is not None

    # Only the wrap from the last state breaks this step property.
    # Keep the positive engine answer and both valid temporal products.
    broken_step = "cycling_step.spock"
    exercise.place(broken_step, text.replace("next.n >= 0", "self.phase == 0 || next.n >= self.n"))
    job, inputs = exercise.job("response-step", broken_step, "cycling", exercise.home, engine=engine)
    plan = json.loads((job / "plan.json").read_bytes())
    if not plan["steps"] or not plan["behavior"] or len(plan["holding"]) != 2:
        raise AssertionError(plan)
    exercise.rejected("broken step in last part", "Part111111 failed", check.prove,
                      exercise.lean, exercise.lib, job, inputs)
    if "(kernel)" not in (job / "Part111111.log").read_text():
        raise AssertionError("expected the kernel to reject the last step")

    # Keep the size and every tree boundary, but replace the initial
    # state with its neighbour. Subject must still check the starts.
    job, inputs = exercise.job("response-start", source, "cycling", exercise.home, engine=engine)
    cert = job / "cert.json"
    table = json.loads(cert.read_bytes())
    states = table["states"]
    assert len(states) == 520 and states[0] != states[1]
    states[0] = states[1]
    cert.write_text(json.dumps(table))
    exercise.rejected("missing initial state", "Subject failed", check.prove, exercise.lean, exercise.lib, job, inputs)
    assert "(kernel)" in (job / "Subject.log").read_text()

    # The proposal shares node numbers, but the kernel needs an assignment
    # for each concrete trigger, even one outside the representatives.
    # Damage only the second property in the shared check.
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

    # A whole proof before the suffix proofs shifts their source indices.
    # Each batched entry must still be read at its own occurrence.
    mixed = "mixed_cycling.spock"
    exercise.place(mixed, text.replace("% 260", "% 1").replace(
        "    fn answers()", "    fn once() -> Temporal { eventually(fn(s: State) { s.phase == 0 }) }\n"
        "    fn answers()").replace("[State::returns", "[State::once, State::returns"))
    small = exercise.run(mixed, "cycling", "verified-full", cwd=exercise.home, room=())
    assert [p["open"] for p in small["behavior"]["properties"]] == [False, False, False], small

    # Keep the same number of paths, but remove coverage of one state
    # only in the last property. The preceding map must not stand in for it.
    job, inputs = exercise.job("response-ways", mixed, "cycling", exercise.home,
                               engine=exercise.exported(mixed, "cycling", cwd=exercise.home))
    plan = json.loads((job / "plan.json").read_bytes())
    holding = plan["holding"]
    path = job / "temporal.json"
    proofs = json.loads(path.read_bytes())
    whole, earlier, later = [proofs["properties"][key]["proof"] for key in holding]
    assert "suffixes" not in whole and "suffixes" in earlier and "suffixes" in later
    assert plan.get("suffixKeys") == holding[1:], plan
    ways = later["ways"]
    assert ways == earlier["ways"] and len(ways) == 2
    ways[1] = ways[0]
    path.write_text(json.dumps(proofs))
    exercise.rejected("missing fair path", "Verify failed", check.prove, exercise.lean, exercise.lib, job, inputs)
    assert "(kernel)" in (job / "Verify.log").read_text()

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
