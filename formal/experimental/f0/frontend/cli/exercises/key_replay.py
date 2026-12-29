"""Exercise deferred map replay through the source command and its release audit."""
from __future__ import annotations

import json
from hashlib import sha256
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

    def stage(label: str, raw: bytes, proof: int | str,
              proposed: check.Proposed | None = None) -> tuple[Path, dict[str, bytes], check.Proposed]:
        request, digest = json.loads(raw), sha256(raw).hexdigest()
        if proposed is None:
            proposed, outcome, reason, _ = check.proposal(lean, lib, request, monotonic())
            assert proposed is not None, (outcome, reason)
        job = exercise.home / "jobs" / label
        job.mkdir(parents=True)
        asked = dict(request, engine=dict(induction=proposed.covers))
        inputs = check.stage(job, asked, digest, plain=True)
        check.propose(lean, lib, job, inputs, fixture=proposed.fixture)
        assert (job / "key.json").is_file() and not (job / "sym.json").exists()
        evidence = json.loads(inputs["key.json"])
        assert evidence == dict(request=digest, proof=proof) and type(evidence["proof"]) is type(proof), evidence
        print(json.dumps({label: evidence}), flush=True)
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
        job, inputs, proposal = stage("keys-" + selected, exercise.request(path, selected), proof)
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

    domain, original = "key_inputs/key_domain.spock", "type Id = 4..=5;\n"
    exercise.place(domain, original)
    raw = exercise.request(entry, name, cwd=exercise.home)
    job, inputs, proposal = stage("keys", raw, 2)
    path = str(exercise.home / entry)
    assert exercise.report(path, name)["outcome"] == {"kind": "ok"}
    installed = exercise.run(entry, name, "verified-full", cwd=exercise.home, keep_receipt=True)
    assert installed["engine"] == "induction" and installed["receipt"]["invariants"] == "proposed", installed
    short = copytree(job, job.with_name("short-keys"))
    altered = dict(inputs)
    altered["key.json"] = inputs["key.json"].replace(b'"proof":2', b'"proof":1')
    assert altered != inputs
    (short / "key.json").write_bytes(altered["key.json"])
    exercise.rejected("one live key remains", "Verify failed", check.prove, lean, lib, short, altered)

    verified = replay(job, inputs)
    donor = copytree(job, job.with_name("good-keys"))
    exercise.place(domain, "type Id = 7..=8;\n")
    other, changed, _ = stage("other-keys", exercise.request(entry, name, cwd=exercise.home), 2)
    assert inputs["request"] != changed["request"]
    exercise.lend(job, other)
    exercise.rejected("changed import", "Audit failed", check.inspect_job, lean, lib, other, changed)
    (job / "key.json").write_bytes(changed["key.json"])
    exercise.rejected("foreign evidence", "Audit failed", check.inspect_job, lean, lib, job, inputs)
    assert "key evidence drift" in (job / "Audit.log").read_text()

    # Restore the donor's domain. Only the progress obligation changes.
    exercise.place(domain, original)
    exercise.mutate(entry, path, ("deadlock = false", "deadlock = true"))
    ordinary = exercise.report(path, name)
    assert ordinary["outcome"] == {"kind": "deadlock"} and not ordinary["unchecked"], ordinary
    assert ordinary["expected"] == "ok" and len(ordinary["trace"]) == 3, ordinary
    for count, step in enumerate(ordinary["trace"]):
        state = step["state"]
        assert type(state["counter"]) is int and state["counter"] == count, state
        keys = sorted(key for key, _ in state["pc"])
        assert keys == [4, 5] and all(type(key) is int for key in keys), state
        assert sorted(pc for _, pc in state["pc"]) == ["Done"] * count + ["Start"] * (2 - count), state
    failed = exercise.run(entry, name, "refuted", cwd=exercise.home, keep_receipt=True)
    assert failed["failure"] == "deadlock" and failed["engine"] == "finite" and failed["states"] == 3, failed
    assert failed["scope"] == dict(omitted=[], constraints=[], pending=[]), failed
    assert installed["receipt"]["request"] != failed["receipt"]["request"]
    print(json.dumps(dict(verified=verified, installed=installed, ordinary=ordinary, refuted=failed)), flush=True)

    # Reuse the good proposal, binding its two rounds to the new request.
    # Only the compiled theorem is borrowed, so the audit must recheck its subject.
    progress = exercise.request(entry, name, cwd=exercise.home)
    assert raw != progress
    bad, forced, _ = stage("keys-progress", progress, 2, proposed=proposal)
    assert inputs["request"] != forced["request"] and inputs["graph.json"] != forced["graph.json"]
    exercise.lend(donor, bad)
    exercise.rejected("changed deadlock", "Audit failed", check.inspect_job, lean, lib, bad, forced)
    log = (bad / "Audit.log").read_text()
    mismatch = next((line for line in log.splitlines() if "type mismatch" in line.lower()), None)
    assert mismatch, log
    print(mismatch, flush=True)

    # The terminal state really is a deadlock when the source requires progress.
    broken = exercise.mutate("key_deadlock.spock", source, ("deadlock = false", "deadlock = true"))
    failed = exercise.run(broken, model, "refuted", cwd=exercise.home)
    assert failed["failure"] == "deadlock", failed
