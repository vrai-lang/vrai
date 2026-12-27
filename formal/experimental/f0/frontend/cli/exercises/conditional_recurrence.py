"""Constrained implication and separate premise evidence through the installed command."""
import json
import tempfile
from pathlib import Path

import check


def conditional_recurrence(exercise) -> None:
    from exercise import CONSENT, ROOT
    from test_corpus import corpus
    from v11_recurrence.run import RECURRENCE, run

    source = "formal/experimental/f0/frontend/v11_recurrence/controls.spock"
    with tempfile.TemporaryDirectory() as tmp:
        job = Path(tmp)
        (job / "graph.json").write_text(json.dumps(exercise.graph(source)))
        name = "V11RecurrenceControls"
        (job / f"{name}.lean").write_bytes((check.HERE.parent / "v11_recurrence" / f"{name}.lean").read_bytes())
        check.compile_module(exercise.lean, exercise.lib, job, name)

        # The shared reduction must check both conjuncts independently.
        assert run(exercise.lean, exercise.lib, job, "finished", RECURRENCE) == "checked"
        part = (job / "Part.lean").read_text()
        for bad, before, after in (("NoClosure", "goodC subject.context t", "goodC subject.context .leaf"),
                                   ("NoRoutes", "route subject ways", "route subject .leaf")):
            # Keep the states to check, but supply an empty set of allowed
            # successors or an empty route map. Change the projection type too.
            (job / f"{bad}.lean").write_text(part.replace(before, after))
            exercise.rejected(bad, f"{bad} failed", check.compile_module, exercise.lean, exercise.lib, job, bad)
            log = (job / f"{bad}.log").read_text()
            assert "(kernel) application type mismatch" in log, log

    for model, premise in [("finished", "witnessed"), ("separate", "impossible"), ("implicit_idle", "unknown"),
                           ("siblings", "unknown")]:
        status = "verified-projected" if model == "siblings" else "verified-full-constrained"
        result = exercise.run(source, model, status, CONSENT, keep_receipt=True)
        corpus["shaped"](result)
        assert result["receipt"]["statement"] == "RecurrenceStatementV11.Claim", result
        proof = result["conditional_recurrence"]
        assert proof["index"] == 0 and proof["premise"] == premise, result
        if model == "finished":
            # A complete witnessed reply cannot replace another model's vacuous implication.
            exercise.tampered("another recurrence request", f"result = {result!r}", "stale receipt", source, "separate")
        if model == "siblings":
            assert {key for key, _ in result["scope"]["omitted"]} == {"properties", "fairness"}, result
            assert result["confined"]["properties"][1]["open"], result

    # An expectation needs the ordinary omission proof, even if recurrence would otherwise close.
    for word in ("ok", "deadlock", "empty_init"):
        name = f"recurrence_expect_{word}.spock"
        exercise.place(name, (ROOT / source).read_text() + f"\nmodel requested {{ ..finished; expect = {word}; }}\n")
        result = exercise.run(name, "requested", "verified-projected", CONSENT, cwd=exercise.home, keep_receipt=True)
        assert result["receipt"]["statement"] == "SourceStatementV11.Claim", result
        assert "conditional_recurrence" not in result, result
        assert {key for key, _ in result["scope"]["omitted"]} == {"expect", "properties", "fairness"}, result
        [omission] = result["omissions"]
        assert omission["setting"] in result["scope"]["omitted"] and omission["setting"][0] == "expect", result
        assert omission["reason"] == {"test-expectation": word}, result

    for model in ("stutter", "common", "malformed_guard", "raw", "blocked", "trapped", "bad_goal"):
        exercise.run(source, model, "unverified")
    outcome = exercise.report(source, "common")["outcome"]
    assert outcome.get("cause", outcome["kind"]) == "property", outcome

    exercise.tampered("another premise", "result['receipt']['conditional_recurrence']['premise'] = 'impossible'",
                      "swapped conditional recurrence", source, "finished")
    exercise.tampered("another occurrence", """for obj in [result, result['receipt']]:
    obj['conditional_recurrence']['index'] = 1""", "conditional recurrence occurrence drift", source, "siblings")
