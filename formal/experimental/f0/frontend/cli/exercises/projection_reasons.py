"""Projected attempts explain why a temporal property was left open."""
from __future__ import annotations

import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def cycle_omissions(omitted: object) -> bool:
    # JSON 2.0 compares equal to 2 in Python.
    return (isinstance(omitted, list) and omitted == [["fairness", 2], ["properties", 3]]
            and all(type(position) is int for _, position in omitted))


def explained_attempt(result: dict, rows: list[dict]) -> dict | None:
    """Find the audited cycle projection before looking at its diagnostic."""
    if (result["status"] != "verified-projected" or result.get("engine") != "finite"
            or "reason" in result or not cycle_omissions(result["scope"]["omitted"])):
        return None
    receipt = result["receipt"]
    # Report.route uses slots for this unconstrained 513-state closure. A
    # proposed induction can tie on statement and omissions, but stronger
    # keeps the finite result on a tie, regardless of which ran first.
    matches = [row for row in rows
               if row["model"] == "cycle" and row["request"] == receipt["request"]
               and row["status"] == result["status"] and row["statement"] == receipt["statement"]
               and row["route"] == "slots" and cycle_omissions(row.get("omitted"))]
    if len(matches) != 1:
        return None
    [attempt] = matches
    for stage in ("replay", "audit"):
        cost = attempt.get(stage)
        count = cost.get("processes") if isinstance(cost, dict) else None
        if type(count) is not int or count <= 0:
            return None
    # Each projection must still name both omissions. Only the winning
    # attempt can explain why the temporal search left them open.
    for row in rows:
        if row["status"] == result["status"]:
            reason = row.get("reason")
            if not (isinstance(reason, str) and re.search(r"\bfairness@2\b", reason)
                    and re.search(r"\bproperties@3\b", reason)):
                return None
    if "temporal search needs at most 512 states, got 513, no layered proof" not in attempt["reason"]:
        return None
    return attempt


def check_splices(result: dict, attempt: dict) -> None:
    # Both rows still name both omissions. Only the donor explains the limit.
    labels = dict(attempt, reason="projected: fairness@2, properties@3")
    request = attempt["request"]
    foreign = dict(attempt, request=("1" if request[0] == "0" else "0") + request[1:])
    proposal = dict(attempt, route="proposed")
    assert explained_attempt(result, [labels, foreign]) is None
    assert explained_attempt(result, [labels, proposal]) is None
    assert explained_attempt(result, [attempt, labels]) is None  # Ambiguous even with just one explanation.
    assert explained_attempt(dict(result, engine="induction"), [attempt]) is None

    failed = dict(model="cycle", request=request, route="proposed", status="unverified", statement="-",
                  reason="no symbolic proof", replay=dict(processes=0), audit=dict(processes=0))
    assert explained_attempt(result, [foreign, attempt, failed]) is attempt
    assert explained_attempt(result, [dict(labels, route="proposed"), attempt]) is attempt
    for changed in (
        foreign, proposal, dict(attempt, model="other"), dict(attempt, statement="StepStatementV11.Claim"),
        dict(attempt, status="unverified"), dict(attempt, omitted=[["fairness", 2], ["properties", 4]]),
        dict(attempt, omitted=[["fairness", 2.0], ["properties", 3]]),
        dict(attempt, reason=attempt["reason"].replace("fairness@2", "fairness@20")),
    ):
        assert explained_attempt(result, [changed]) is None, changed
    for stage in ("replay", "audit"):
        for count in (0, -1, True, 1.0):
            changed = attempt | {stage: dict(attempt[stage], processes=count)}
            assert explained_attempt(result, [changed]) is None, changed


def projection_reasons(exercise: Exercise) -> None:
    """A cycle with more states than the temporal search can inspect."""
    from exercise import CONSENT, CONSENT_REQUIRED

    source = "long_cycle.spock"
    text = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: (self.n + 1) % 513 } }
    fn back(self) -> Bool { self.n == 0 }
    fn recurring() -> Temporal { always(eventually(State::back)) }
}
model cycle {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::recurring];
}
"""

    def run(status: str, *args: str) -> tuple[dict, list[dict]]:
        # The logger appends, and another group also writes long_cycle.spock.
        with TemporaryDirectory(dir=exercise.home) as directory:
            home = Path(directory)
            (home / source).write_text(text)
            log = home / "cycle-attempts.jsonl"
            result = exercise.run(source, "cycle", status, *args, room=(), cwd=home,
                                  keep_receipt=True, SPOCK_SOURCE_COSTS=str(log))
            raw = log.read_text()
            print(json.dumps(result), raw, sep="\n", end="", flush=True)
            return result, [json.loads(line) for line in raw.splitlines()]

    result, rows = run("verified-projected", CONSENT)
    attempt = explained_attempt(result, rows)
    assert attempt is not None, (result, rows)
    check_splices(result, attempt)

    denied, refusals = run("unverified")
    assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == result["scope"], denied
    assert cycle_omissions(denied["scope"]["omitted"]), denied
    assert refusals and all(row["status"] == "unverified" for row in refusals), refusals
