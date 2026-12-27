"""Past properties above the replay cap, through the experimental driver."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def history_induction(exercise: Exercise) -> None:
    import check
    from test_corpus import corpus

    # Two independent choices give 16,384 starts, already above the state replay cap.
    switch = "formal/experimental/f0/frontend/v11_past/controls/induction.spock"
    source = exercise.mutate(
        "wide_history.spock", switch,
        ("id: Int", "id: Int, shard: Int"),
        ("0..=1023);", "0..=127);\n        let shard = one_of(0..=127);"),
        ("id: id", "id: id, shard: shard"),
        ("model switch_history {", "model switch_history {\n    step_properties = [];"))
    model = "switch_history"
    engine = exercise.exported(source, model, cwd=exercise.home)
    assert engine and "large" in engine and engine.get("history") is True, engine
    full = exercise.run(source, model, "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    corpus["shaped"](full)
    corpus["parity"]((source, model), full, dict(outcome="safe", scope="projected", constraints="-",
                                               exclusions="step_properties@0,properties@3", states="32768"))
    assert exercise.stated[source, model] == "PastStatementV11.Claim"
    assert full["engine"] == "induction" and full["step_properties"]["names"] == [], full
    assert [(p["index"], p["asks"], p["open"]) for p in full["past"]["properties"]] == [
        (i, "past", False) for i in range(6)]
    broken = exercise.exported(source, "stutter_breaks", cwd=exercise.home)
    assert broken == {"large": True}, broken
    exercise.run(source, "stutter_breaks", "unverified", cwd=exercise.home, room=())

    # A refusal alone does not establish a violation. Check the same switch with one ID
    # and require a counterexample that uses two consecutive implicit stutters.
    small = exercise.mutate("one_id.spock", switch, ("0..=1023", "1..=1"))
    bad = exercise.run(small, "repeated_stutter_breaks", "refuted", cwd=exercise.home, room=())
    assert [s["on"] for s in bad["past"]["lasso"]["states"]] == [False, True, True, True], bad

    # The predicates stay fixed. A write to another field still makes a
    # previous distinct state, even inside historically.
    distinct = exercise.run(small, "clear_distinct", "refuted", cwd=exercise.home, room=())
    assert [(s["id"], s["on"]) for s in distinct["past"]["lasso"]["states"]] == [
        (1, False), (0, False)], distinct

    # No invariant is declared for the level. Its stutter condition has to be
    # established at the starts and preserved at every destination.
    levels = "formal/experimental/f0/frontend/v11_past/controls/stays.spock"
    wide = exercise.mutate(
        "wide_levels.spock", levels,
        ("level: Int", "level: Int, id: Int, shard: Int"),
        ("State { level: 0 }", "let id = one_of(0..=127); let shard = one_of(0..=127); "
                              "State { level: 0, id: id, shard: shard }"),
        ("State { level: 3 }", "State { level: 3, id: 0, shard: 0 }"),
        ("State { level: if self.level == 0 { 1 }", "Self { ..self, level: if self.level == 0 { 1 }"),
        ("State { level: if self.level == 0 { 3 }", "Self { ..self, level: if self.level == 0 { 3 }"))
    verified = exercise.run(wide, "low_levels", "verified-full", cwd=exercise.home, room=())
    assert verified["engine"] == "induction" and len(verified["past"]["properties"]) == 5, verified
    for name, trace in [("high_start", [3, 3]), ("high_step", [0, 3, 3])]:
        high = exercise.run(levels, name, "refuted", room=())
        assert [s["level"] for s in high["past"]["lasso"]["states"]] == trace, high

    # Even with matching provenance, a relabelled small finite proof disagrees with Spock's search.
    exercise.tampered("forged history induction",
                      "result['engine'] = 'induction'; result['receipt']['invariants'] = 'proposed'",
                      "history strategy drift", "spock/specs/history_idioms.spock", "clean_native")

    # Even if the engine proposed the right scope, the writer cannot drop a monitor.
    job, inputs = exercise.job("missing-history", source, model, cwd=exercise.home, engine=engine)
    assert not (job / "cert.json").exists() and not (job / "past.json").exists()
    path = job / "sym.json"
    certificate = json.loads(path.read_bytes())
    certificate["proofs"].pop()
    path.write_text(json.dumps(certificate))
    exercise.rejected("missing history", "Verify failed", check.prove, exercise.lean, exercise.lib, job, inputs)
