"""Source-only fair progress through the experimental command."""
from __future__ import annotations

import json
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
    log = exercise.home / "progress-attempts.jsonl"
    full = exercise.run(service, "holds", "verified-full", room=(), keep_receipt=True,
                        SPOCK_SOURCE_COSTS=str(log))
    attempts = [json.loads(line) for line in log.read_text().splitlines()]
    assert attempts[-1]["statement"] == full["receipt"]["statement"], attempts
    assert attempts[-1]["route"] == "progress" and attempts[-1]["status"] == full["status"], attempts
    assert attempts[-1]["request"] == full["receipt"]["request"], attempts
    assert all(attempts[-1][stage]["processes"] for stage in ("proposal", "replay", "audit")), attempts
    corpus["shaped"](full)
    key = (service, "holds")
    row = dict(outcome="safe", scope="projected", constraints="-", exclusions="properties@3,fairness@4", states="12008")
    corpus["parity"](key, full, row)
    assert full["progress"]["strong"] == [True, False, False] and full["progress"]["properties"] == 1, full
    with patch.dict(corpus["stock"].__globals__, BINARY=exercise.binary, CURRENT={key: row}):
        assert corpus["stock"](key, full) == "agrees"
    exercise.tampered("one more property", "result['progress']['properties'] += 1",
                      "progress obligation drift", service, "holds")
    missed = exercise.sent(service, "missed")
    assert "progress" not in missed and "fails" in missed["engine"]["temporal"]["answers"]

    skipped = exercise.home / "constrained-attempts.jsonl"
    projected = exercise.run(signal, "many", "verified-projected", CONSENT, room=(), keep_receipt=True,
                             SPOCK_SOURCE_COSTS=str(skipped))
    assert all(json.loads(line)["route"] != "progress" for line in skipped.read_text().splitlines())
    corpus["shaped"](projected)
    corpus["parity"]((signal, "many"), projected, dict(outcome="safe", scope="projected", constraints="constraints@3",
                                                      exclusions="fairness@4,properties@5", states="12002"))
    assert "progress" not in projected and projected["scope"]["constraints"] == [["constraints", 3]], projected
    assert sorted(k for k, _ in projected["scope"]["omitted"]) == ["fairness", "properties"], projected

    # Even if asked directly, the progress reader must refuse a constrained graph.
    strong = exercise.sent(signal, "strong")
    assert "progress" not in strong
    for request, reason in [(missed, "descent"), (strong, "no route for constraints")]:
        with tempfile.TemporaryDirectory() as directory:
            job = Path(directory)
            check.progress_job(exercise.lean, exercise.lib, job, request, check.digest_of(request))
            refused = (job / "progress.log").read_text()
            assert reason in refused and not (job / "audited.json").exists(), refused
            print("withheld:", reason, flush=True)
