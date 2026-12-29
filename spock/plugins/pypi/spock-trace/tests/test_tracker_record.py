import pytest

from spock_trace import CoverageTracker, TraceCoverage, TraceReport

GIVE = TraceCoverage(
    actions=("S::give",),
    leaf_actions=("S::give", "S::take"),
    missing_actions=("S::take",),
    observed_fields=("acct.y",),
    spec_fields=("acct.x", "acct.y"),
    missing_fields=("acct.x",),
    stutters=0,
)
TAKE = TraceCoverage(
    actions=("S::take",),
    leaf_actions=("S::give", "S::take"),
    missing_actions=("S::give",),
    observed_fields=("acct.x",),
    spec_fields=("acct.x", "acct.y"),
    missing_fields=("acct.y",),
    stutters=1,
)


def report(
    coverage: TraceCoverage | None, kind: str = "matches", exit_code: int = 0
) -> TraceReport:
    return TraceReport(
        version=3,
        spec="probe.spock",
        model="M",
        trace="-",
        outcome={"kind": kind},
        states=3,
        matched=3,
        most=1,
        generated=4,
        seconds=0.1,
        behavior=(),
        coverage=coverage,
        exit_code=exit_code,
    )


@pytest.mark.parametrize(
    ("kind", "exit_code"), [("coverage", 16), ("coverage", 0), ("matches", 16)]
)
def test_failed_take_cannot_complete_coverage(kind: str, exit_code: int) -> None:
    tracker = CoverageTracker()
    tracker.record(report(GIVE))
    before = tracker.check(require_all_actions=True, require_all_fields=True)
    assert not before.ok
    assert before.missing_actions == ("S::take",)
    assert before.missing_fields == ("acct.x",)

    tracker.record(report(TAKE, kind, exit_code))
    assert tracker.check(require_all_actions=True, require_all_fields=True) == before
    assert (tracker.traces, tracker.lines, tracker.stutters) == (1, 3, 0)

    tracker.record(report(TAKE))
    tracker.assert_coverage(require_all_actions=True, require_all_fields=True)
    assert (tracker.traces, tracker.lines, tracker.stutters) == (2, 6, 1)


@pytest.mark.parametrize("failed_summary", [None, TAKE])
def test_match_without_summary_counts_only_its_own_trace_and_lines(
    failed_summary: TraceCoverage | None,
) -> None:
    tracker = CoverageTracker()
    tracker.record(report(failed_summary, "diverges", 14))
    assert (tracker.traces, tracker.lines, tracker.stutters) == (0, 0, 0)

    tracker.record(report(None))
    assert (tracker.traces, tracker.lines, tracker.stutters) == (1, 3, 0)
    assert not tracker.actions and not tracker.leaf_actions
    assert not tracker.fields and not tracker.spec_fields
