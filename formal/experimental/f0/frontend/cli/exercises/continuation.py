from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check
from exercise import CONSENT, CONSENT_REQUIRED

if TYPE_CHECKING:
    from exercise import Exercise


def large_branch(exercise: Exercise) -> None:
    """A complete hunt can supply the common future past the ordinary replay cap."""
    source = "formal/experimental/f0/frontend/cli/continuation.spock"
    wide = exercise.mutate("many_branches.spock", source,
                           ("any { State { x: 1 }, State { x: 2 } }", "any i in 1..=10000 { State { x: i } }"),
                           ("self.x <= 2", "self.x <= 10000"))
    with (exercise.home / wide).open("a") as out:
        out.write("\nmodel bounded { ..both; constraints = [State::safe]; }\n")
    request = exercise.sent(wide, "both", cwd=exercise.home)
    assert "certificate" in request["engine"], request["engine"].keys()
    assert len(request["engine"]["certificate"]["nodes"]) == 10001
    assert exercise.exported(wide, "bounded", cwd=exercise.home) == {"large": True}
    assert exercise.exported(wide, "both", "--experimental-source-limit", "10000",
                             cwd=exercise.home) == {"large": True}


def continuation(exercise: Exercise) -> None:
    """Rust accepts safety on both branches. Lean also needs a fair future from each."""
    from test_corpus import corpus

    large_branch(exercise)

    source = "formal/experimental/f0/frontend/cli/continuation.spock"
    for model in ("trapped", "faulty", "incompatible"):
        assert exercise.report(source, model)["outcome"]["kind"] == "ok"
        left = exercise.run(source, model, "verified-projected", CONSENT)
        assert left["scope"]["omitted"] == [["fairness", 2]], left
        assert "continuation" not in left, left
    refused = exercise.finite(dict(graph=exercise.graph(source), model="trapped", consent=False, limit=10000))
    assert refused["status"] == "unverified" and refused["reason"] == CONSENT_REQUIRED, refused
    proved = exercise.run(source, "both", "verified-full", keep_receipt=True)
    assert "scope" not in proved and [x["strong"] for x in proved["continuation"]] == [False, True], proved
    corpus["parity"]((source, "both"), proved, dict(outcome="safe", scope="projected", constraints="-",
                                                   exclusions="fairness@2", states="3"))
    more = exercise.run(source, "more", "verified-projected", CONSENT)
    assert more["scope"]["omitted"] == [["expect", 4]], more

    # Bypass selection. All states exist in both closures, but the proposed
    # path out of 2 is illegal on the trapped branch.
    good, _ = exercise.job("common-future", source, "both")
    bad, inputs = exercise.job("no-future", source, "trapped")
    (bad / "continuation.json").write_bytes((good / "continuation.json").read_bytes())
    plan = bad / "plan.json"
    plan.write_text(json.dumps(dict(json.loads(plan.read_bytes()), continuation=True)))
    exercise.rejected("illegal exit", "Verify failed", check.prove, exercise.lean, exercise.lib, bad, inputs)
    assert "goes" in (bad / "Verify.log").read_text()

    # A root between two slot slices. Closure alone still holds when the
    # continuation table loses all its paths.
    wide = exercise.mutate("wide.spock", source,
                           ("any { State { x: 1 }, State { x: 2 } }", "any i in 1..=32 { State { x: i } }"),
                           ("self.x <= 2", "self.x <= 32"))
    for missing in (False, True):
        job, inputs = exercise.job(f"slot-future-{missing}", wide, "both", exercise.home)
        plan = job / "plan.json"
        selected = json.loads(plan.read_text())
        assert selected["continuation"] and selected["route"] == "slots", selected
        plan.write_text(json.dumps(dict(selected, depth=1)))
        if missing:
            (job / "continuation.json").write_text("[]")
            try:
                check.prove(exercise.lean, exercise.lib, job, inputs)
            except check.Refusal as error:
                assert str(error) in ("Part0 failed", "Part1 failed"), error
                assert "(kernel)" in (job / f"{str(error).split()[0]}.log").read_text()
            else:
                raise AssertionError("closure with no continuation paths was accepted")
        else:
            check.prove(exercise.lean, exercise.lib, job, inputs)
            assert check.inspect_job(exercise.lean, exercise.lib, job, inputs)["status"] == "verified-full"

    # Every fair continuation must finish with the entire cycle. Removing
    # its last state leaves all the earlier steps legal but breaks the return.
    ring = "continuation_ring.spock"
    (exercise.home / ring).write_text("""
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action advance(self) -> State { State { x: (self.x + 1) % 65 } }
    fn safe(self) -> Bool { self.x < 65 }
}
model cycle {
    init = State::init;
    next = State::advance;
    fairness = [weakly_fair(State::advance)];
    invariants = [State::safe];
}
""")
    job, inputs = exercise.job("cycle", ring, "cycle", exercise.home)
    plan = job / "plan.json"
    selected = json.loads(plan.read_text())
    assert selected["route"] == "slots" and selected["continuation"], selected
    plan.write_text(json.dumps(dict(selected, depth=1)))
    check.prove(exercise.lean, exercise.lib, job, inputs)
    assert check.inspect_job(exercise.lean, exercise.lib, job, inputs)["status"] == "verified-full"
    file = job / "continuation.json"
    ways = json.loads(file.read_bytes())
    loop = next(y for _, y in ways if isinstance(y, dict))
    assert len(loop["states"]) == 65
    loop["states"].pop()
    file.write_text(json.dumps(ways))
    try:
        check.prove(exercise.lean, exercise.lib, job, inputs)
    except check.Refusal as error:
        part = str(error).removesuffix(" failed")
        assert part.startswith("Part") and "(kernel)" in (job / f"{part}.log").read_text(), error
    else:
        raise AssertionError("a loop with an illegal return was accepted")
