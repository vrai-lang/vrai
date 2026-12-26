"""Exercise deferred map replay through the source command and its release audit."""
from __future__ import annotations

import json
from pathlib import Path
from shutil import copytree
from time import monotonic
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def key_replay(exercise: Exercise) -> None:
    from test_corpus import corpus

    lean, lib = exercise.lean, exercise.lib

    def stage(label: str, request: dict, proof: int | str) -> tuple[Path, dict[str, bytes], check.Proposed]:
        proposed, outcome, reason, _ = check.proposal(lean, lib, request, monotonic())
        assert proposed is not None, (outcome, reason)
        job = exercise.home / "jobs" / label
        job.mkdir(parents=True)
        asked = dict(request, engine=dict(induction=proposed.covers))
        inputs = check.stage(job, asked, check.digest_of(request), plain=True)
        check.propose(lean, lib, job, inputs, fixture=proposed.fixture)
        assert (job / "key.json").is_file() and not (job / "sym.json").exists()
        assert json.loads(inputs["key.json"]) == dict(request=check.digest_of(request), proof=proof)
        return job, inputs, proposed

    def replay(job: Path, inputs: dict[str, bytes]) -> dict:
        check.prove(lean, lib, job, inputs)
        verified = check.inspect_job(lean, lib, job, inputs)
        assert verified["status"] == "verified-full" and verified["receipt"]["invariants"] == "proposed", verified
        assert "legacy 0/0, search 0/0" in (job / "Audit.log").read_text()
        return verified

    source, model = "spock/specs/increment_abstract.spock", "two_threads"
    cyclic = "spock/specs/barrier.spock"
    for path, selected, proof in [(source, model, 2), (cyclic, "six", "cycle")]:
        result = exercise.run(path, selected, "verified-full")
        assert result["engine"] == "induction", result
        assert exercise.report(path, selected)["outcome"]["kind"] == "ok"
        job, inputs, proposal = stage("keys-" + selected, exercise.sent(path, selected), proof)
        verified = replay(job, inputs)
        corpus["shaped"](verified)
        corpus["parity"]((path, selected), verified)
        assert verified.pop("receipt")["statement"] == exercise.stated[path, selected]
        assert verified == result
        if proof == "cycle":
            assert result["step_properties"] == dict(position=3, names=["barrier_property"])
            wrong = exercise.mutate("key_step.spock", cyclic, ("next.pc[q] == B1", "next.pc[q] == B0"))
            refuted = exercise.run(wrong, selected, "refuted", cwd=exercise.home)
            assert refuted["failure"] == {"stepPropertyFalse": {"slot": 0}}, refuted
            # Even with a genuine proposal from the good source, replay must
            # check the new property independently of the engine's counterexample.
            bad, forced = exercise.job("broken-key-step", wrong, selected, exercise.home,
                                       engine=dict(induction=proposal.covers), fixture=proposal.fixture)
            exercise.rejected("false step", "Verify failed", check.prove, lean, lib, bad, forced)

    # Move the key domain into an import, rename the model, and change only
    # the imported range between two requests with the same entry text.
    (exercise.home / "key_inputs").mkdir()
    entry, name = "key_inputs/key_entry.spock", "workers"
    exercise.mutate(entry, source, ("type Thread = 1..=2;", "use key_domain;\ntype Thread = key_domain::Id;"),
                    ("model two_threads", "model workers"))

    def imported(label: str, start: int) -> tuple[Path, dict[str, bytes]]:
        exercise.place("key_inputs/key_domain.spock", f"type Id = {start}..={start + 1};\n")
        job, inputs, _ = stage(label, exercise.sent(entry, name, cwd=exercise.home), 2)
        return job, inputs

    job, inputs = imported("keys", 4)
    assert exercise.run(entry, name, "verified-full", cwd=exercise.home)["engine"] == "induction"
    short = copytree(job, job.with_name("short-keys"))
    altered = dict(inputs)
    altered["key.json"] = inputs["key.json"].replace(b'"proof":2', b'"proof":1')
    assert altered != inputs
    (short / "key.json").write_bytes(altered["key.json"])
    exercise.rejected("one live key remains", "Verify failed", check.prove, lean, lib, short, altered)

    replay(job, inputs)
    other, changed = imported("other-keys", 7)
    assert inputs["request"] != changed["request"]
    exercise.lend(job, other)
    exercise.rejected("changed import", "Audit failed", check.inspect_job, lean, lib, other, changed)
    (job / "key.json").write_bytes(changed["key.json"])
    exercise.rejected("foreign evidence", "Audit failed", check.inspect_job, lean, lib, job, inputs)
    assert "key evidence drift" in (job / "Audit.log").read_text()

    # The terminal state really is a deadlock when the source requires progress.
    broken = exercise.mutate("key_deadlock.spock", source, ("deadlock = false", "deadlock = true"))
    failed = exercise.run(broken, model, "refuted", cwd=exercise.home)
    assert failed["failure"] == "deadlock", failed
