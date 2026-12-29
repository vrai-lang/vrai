"""Require a checked fixed-width fault, even when wrapping would give a value."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def matches(failure: dict, kind: str, slot: int) -> bool:
    # JSON true compares equal to 1 in Python.
    return failure == {kind: {"slot": slot}} and type(failure[kind]["slot"]) is int


def fixed_faults(exercise: Exercise) -> None:
    from exercise import CONSENT

    source = "formal/experimental/f0/frontend/cli/fixed_faults.spock"
    for model in ("add", "sub", "mul", "negate", "divide", "residue", "narrow",
                  "negative", "to_signed", "shift", "backwards"):
        report = exercise.report(source, model)
        outcome = report["outcome"]
        assert (outcome["kind"], outcome.get("cause")) == ("error", "undefined"), (model, report)
        assert [step["state"] for step in report["trace"]] == [{"n": 0}, {"n": 1}], (model, report)
        result = exercise.run(source, model, "refuted", room=())
        assert result["states"] == 2 and matches(result["failure"], "predicateFault", 0), result

    entry = "ordered_faults.spock"

    def ordered(*after_safe: str) -> dict:
        # Keep the entry, model and toggle fixed, even across the receipt swap.
        duties = ("safe", *after_safe)
        names = ", ".join(f"State::{duty}" for duty in duties)
        exercise.mutate(
            entry, source,
            ("    fn add(self)", """    fn safe(self) -> Bool { self.n <= 1 }
    fn breaks_at_one(self) -> Bool { self.n == 0 }
    fn add(self)"""),
            ("[State::add]", f"[{names}]"),
        )
        report = exercise.report(str(exercise.home / entry), "add")
        print(names, "ordinary", report, flush=True)
        status = "refuted" if after_safe else "verified-full"
        result = exercise.run(entry, "add", status, CONSENT, cwd=exercise.home, keep_receipt=True)
        print(names, "checked", result["receipt"], flush=True)
        assert result["receipt"]["statement"] == "SourceStatementV11.Claim", result
        outcome = report["outcome"]
        if status == "verified-full":
            assert outcome == {"kind": "ok"} and report["distinct"] == 2 and not report["unchecked"], report
            return result

        # Rust stops at the first failing duty. A checked occurrence does
        # not certify that search order: Program.look checks faults first.
        assert [step["state"] for step in report["trace"]] == [{"n": 0}, {"n": 1}], report
        if duties[1] == "add":
            assert (outcome["kind"], outcome.get("cause")) == ("error", "undefined"), report
        else:
            assert outcome == {"kind": "invariant", "name": "State::breaks_at_one"}, report

        if "add" in duties:
            kind, other, slot = "predicateFault", "predicateFalse", duties.index("add")
        else:
            kind, other, slot = "predicateFalse", "predicateFault", duties.index("breaks_at_one")
        assert result["states"] == 2 and result["scope"] == dict(omitted=[], constraints=[], pending=[]), result
        assert matches(result["failure"], kind, slot), (duties, report, result)
        assert not matches({other: {"slot": slot}}, kind, slot)
        assert not matches({kind: {"slot": True}}, kind, slot)
        for wrong in range(len(duties)):
            if wrong != slot:
                assert not matches({kind: {"slot": wrong}}, kind, slot)
        return result

    ordered()
    ordered("add")
    ordered("breaks_at_one")
    earlier = ordered("add", "breaks_at_one")["receipt"]
    later = ordered("breaks_at_one", "add")["receipt"]
    assert earlier["request"] != later["request"], (earlier, later)
    exercise.tampered("receipt before reordering", f"result['receipt'] = {earlier!r}", "stale receipt",
                      entry, "add", cwd=exercise.home)
