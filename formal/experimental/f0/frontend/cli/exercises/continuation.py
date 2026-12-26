from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check
from exercise import CONSENT, CONSENT_REQUIRED

if TYPE_CHECKING:
    from exercise import Exercise


def continuation(exercise: Exercise) -> None:
    """Rust accepts safety on both branches. Lean also needs a fair future from each."""
    from test_corpus import corpus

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
