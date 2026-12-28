"""Temporal binders and fairness binders in the same source request."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def bound_properties(exercise: Exercise) -> None:
    from exercise import CONSENT, broken, within

    source = "visits.spock"
    (exercise.home / source).write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action cycle(self) -> State { State { n: (self.n + 1) % 70 } }
    fn low(self) -> Bool { self.n <= 1 }
    fn visits() -> Temporal {
        all k in 0..2 { eventually(fn(s: State) { s.n == k }) }
    }
    fn misses() -> Temporal {
        all k in 0..3 { eventually(fn(s: State) { s.n == k }) }
    }
    fn paired() -> Temporal {
        all i in 0..2 {
            exists j in 1..3 { eventually(fn(s: State) { s.n == i && j == i + 1 }) }
        }
    }
    fn often() -> Temporal {
        all i in 0..10 { always(eventually(fn(s: State) { s.n == 0 || s.n == i })) }
    }
    action tick(self) -> State { State { n: (self.n + 1) % 80 } }
    fn responds() -> Temporal {
        all k in 0..10 { leads_to(fn(s: State) { s.n == 1 }, fn(s: State) { s.n == 0 && k < 10 }) }
    }
    fn missed() -> Temporal {
        all k in 0..10 { leads_to(fn(s: State) { s.n == 1 }, fn(s: State) { s.n == 0 && k < 9 }) }
    }
    fn misses_last() -> Temporal {
        all i in 0..10 { always(eventually(fn(s: State) { s.n == 0 && i < 9 })) }
    }
    fn responses() -> Temporal {
        all i in 0..10 { leads_to(fn(s: State) { s.n == 1 }, fn(s: State) { s.n == i % 2 }) }
    }
    fn leaves_once() -> Temporal {
        all i in 0..2 { eventually(fn(s: State, t: State) { s.n == i && t.n != i }) }
    }
    fn moves() -> Temporal {
        all i in 0..2 { always(eventually(fn(s: State, t: State) { s.n == i && t.n != i })) }
    }
}
model both {
    init = State::init;
    next = State::next;
    fairness = [all i in 0..2 { weakly_fair(State::next) }];
    properties = [State::visits];
}
model third {
    ..both;
    properties = [State::misses];
}
model limited {
    ..both;
    constraints = [State::low];
    properties = [State::paired];
}
model plain {
    ..both;
    fairness = [weakly_fair(State::next)];
}
model wide {
    ..plain;
    properties = [State::often];
}
model replies {
    ..both;
    properties = [State::responds];
}
model late {
    ..both;
    properties = [State::missed];
}
model large {
    ..wide;
    next = State::tick;
    fairness = [weakly_fair(State::tick)];
}
model last {
    ..plain;
    properties = [State::misses_last];
}
model over {
    ..wide;
    next = State::cycle;
    fairness = [weakly_fair(State::cycle)];
}
model moving {
    ..plain;
    properties = [State::moves];
}
model bounded_moves {
    ..moving;
    constraints = [State::low];
}
model mixed {
    ..plain;
    properties = [State::leaves_once, State::responses];
}
""")
    limited = exercise.run(source, "limited", "verified-full-constrained", cwd=exercise.home, room=())
    assert within(limited) == [("live live", True)] and limited["scope"]["constraints"], limited
    # Each value is visited at a different time. In the second request only the last instance fails.
    failed = exercise.run(source, "third", "refuted", cwd=exercise.home, room=())
    assert failed["failure"] == broken(3) and failed["behavior"]["lasso"]["states"], failed
    full = exercise.run(source, "both", "verified-full", cwd=exercise.home, room=())
    assert [e["open"] for e in full["behavior"]["properties"]] == [False], full
    exercise.run(source, "plain", "verified-full", cwd=exercise.home, room=())
    # A single product needs at least 2 * (2^10 - 1) stutter arcs. The suffix
    # products together fit, and one source occurrence still needs all ten.
    wide = exercise.run(source, "wide", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    assert wide["receipt"]["statement"] == "BehaviorStatementV11.Claim", wide
    assert [e["open"] for e in wide["behavior"]["properties"]] == [False], wide
    exercise.run(source, "replies", "verified-full", cwd=exercise.home, room=())
    missed = exercise.run(source, "late", "refuted", cwd=exercise.home, room=())
    assert missed["failure"] == broken(3) and missed["behavior"]["lasso"]["states"], missed

    # A false word from the engine must not turn the late trigger into a proof.
    engine = exercise.exported(source, "late", cwd=exercise.home)
    assert engine is not None
    job, _ = exercise.job("late-reply", source, "late", exercise.home,
                          engine=dict(engine, temporal=dict(answers=["holds"])))
    assert not json.loads((job / "plan.json").read_bytes())["holding"]

    engine = exercise.exported(source, "wide", cwd=exercise.home)
    job, inputs = exercise.job("incomplete-recurrence", source, "wide", exercise.home, engine=engine)
    path = job / "temporal.json"
    data = json.loads(path.read_bytes())
    [entry] = data["properties"].values()
    parts = entry["proof"]["suffixes"]
    assert len(parts) == 10
    parts.pop()
    path.write_text(json.dumps(data))
    exercise.rejected("missing last conjunct", "Verify failed", check.prove, exercise.lean, exercise.lib, job, inputs)
    assert "(kernel)" in (job / "Verify.log").read_text()

    # Ten products each fit individually on the longer cycle. Their sum
    # exceeds the bound, so both settings must remain open.
    costs = exercise.home / "wide.jsonl"
    large = exercise.run(source, "large", "verified-projected", CONSENT, cwd=exercise.home, room=(),
                         SPOCK_SOURCE_COSTS=str(costs))
    assert sorted(k for k, _ in large["scope"]["omitted"]) == ["fairness", "properties"], large
    logs = [json.loads(line) for line in costs.read_text().splitlines()]
    assert any(a["status"] == large["status"] and a["omitted"] == large["scope"]["omitted"]
               and "at least 81840 arcs" in a["reason"] for a in logs), logs

    # With an unread sibling, use ordinary conjunct products. Removing
    # the last one must fail even though the first nine still check.
    job, inputs = exercise.job("short-parts", source, "mixed", exercise.home,
                               engine=exercise.exported(source, "mixed", cwd=exercise.home))
    path = job / "temporal.json"
    data = json.loads(path.read_bytes())
    parts = data["properties"]["3.1"]["proof"]
    assert len(parts) == 10 and sum(len(p["arcs"]) for p in parts) <= 1250, parts
    parts.pop()
    path.write_text(json.dumps(data))
    exercise.rejected("missing last product", "Verify failed", check.prove, exercise.lean, exercise.lib, job, inputs)
    assert "(kernel)" in (job / "Verify.log").read_text()

    failed = exercise.run(source, "last", "refuted", cwd=exercise.home, room=())
    assert failed["failure"] == broken(3) and failed["behavior"]["lasso"]["states"], failed
    # Each product alone fits. Together they exceed the arc budget.
    log = exercise.home / "over.jsonl"
    over = exercise.run(source, "over", "verified-projected", CONSENT, cwd=exercise.home, room=(),
                        SPOCK_SOURCE_COSTS=str(log))
    logs = [json.loads(line) for line in log.read_text().splitlines()]
    assert any(a["status"] == over["status"] and a["omitted"] == over["scope"]["omitted"]
               and "separate products need at least" in a["reason"] and "limit 1250" in a["reason"] for a in logs), logs
    # The behavior reduction requires fair next over the full step relation.
    moving = exercise.run(source, "moving", "verified-full", cwd=exercise.home, room=())
    assert [e["open"] for e in moving["behavior"]["properties"]] == [False], moving
    log = exercise.home / "step.jsonl"
    exercise.run(source, "bounded_moves", "verified-projected", CONSENT, cwd=exercise.home, room=(),
                 SPOCK_SOURCE_COSTS=str(log))
    assert "a binder with a step predicate" in log.read_text(), log.read_text()
    # An unsupported sibling stays open without hiding a checked response.
    log = exercise.home / "mixed.jsonl"
    mixed = exercise.run(source, "mixed", "verified-projected", CONSENT, cwd=exercise.home, room=(),
                         SPOCK_SOURCE_COSTS=str(log))
    assert [e["open"] for e in mixed["behavior"]["properties"]] == [True, False], mixed
    logs = [json.loads(line) for line in log.read_text().splitlines()]
    assert any("properties@3[0] uses a binder with a step predicate" in a["reason"]
               and "properties@3[1]" not in a["reason"] for a in logs), logs

    # The engine has a short fair counterexample even when the whole closure exceeds the product search limit.
    for model in ("all_abort", "all_commit"):
        result = exercise.run("spock/specs/acp_nb.spock", model, "refuted", room=())
        assert result["failure"] == broken(4) and result["behavior"]["lasso"]["states"], result
        assert not result["scope"]["omitted"] and result["behavior"]["fairness"], result
