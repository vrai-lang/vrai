"""Source-only fair progress through the experimental command."""
from __future__ import annotations

import tempfile
from pathlib import Path
from typing import TYPE_CHECKING
from unittest.mock import patch

import check

if TYPE_CHECKING:
    from exercise import Exercise


def fair_progress(exercise: Exercise) -> None:
    from exercise import CONSENT
    from test_corpus import corpus

    controls = "formal/experimental/f0/frontend/v11_progress/auto/controls"
    service, signal = f"{controls}/service.spock", f"{controls}/signal.spock"
    full = exercise.run(service, "holds", "verified-full", room=(), keep_receipt=True)
    corpus["shaped"](full)
    corpus["parity"]((service, "holds"), full, dict(outcome="safe", scope="projected", constraints="-",
                                                  exclusions="properties@3,fairness@4", states="12008"))
    assert full["progress"]["strong"] == [True, False, False] and full["progress"]["properties"] == 1, full
    # A first proof has no ledger verdict. Require the ordinary binary to agree on this independent source.
    key = (service, "holds")
    with patch.dict(corpus["stock"].__globals__, BINARY=exercise.binary, CURRENT={key: dict(outcome="loaded")}):
        assert corpus["stock"](key, full) == "agrees, in no proof ledger"
    exercise.tampered("one more property", "result['progress']['properties'] += 1",
                      "progress obligation drift", service, "holds")
    missed = exercise.sent(service, "missed")
    assert "progress" not in missed and "fails" in missed["engine"]["temporal"]["answers"]

    projected = exercise.run(signal, "many", "verified-projected", CONSENT, room=(), keep_receipt=True)
    corpus["shaped"](projected)
    corpus["parity"]((signal, "many"), projected, dict(outcome="safe", scope="projected", constraints="constraints@3",
                                                      exclusions="fairness@4,properties@5", states="12002"))
    assert projected["response"]["strong"] == [True] and projected["response"]["properties"] == 3, projected
    assert sorted(k for k, _ in projected["scope"]["omitted"]) == ["fairness", "properties"], projected
    exercise.tampered("a weaker clause", "result['response']['strong'][0] = False",
                      "progress obligation drift", signal, "many")

    # The raw fair action offers a change rejected by the state constraint.
    broken = exercise.sent(signal, "blocked")
    strong = exercise.sent(signal, "strong")
    assert strong["progress"]["constrained"]
    for request, constrained, reason in [(broken, True, "fair action may leave the constraint"),
                                         (missed, False, "descent"), (strong, False, "constraint drift")]:
        with tempfile.TemporaryDirectory() as directory:
            job = Path(directory)
            check.progress_job(exercise.lean, exercise.lib, job, request, check.digest_of(request), constrained)
            refused = (job / "progress.log").read_text()
            assert reason in refused and not (job / "audited.json").exists(), refused
            print("withheld:", reason, flush=True)
