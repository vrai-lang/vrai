"""A dropped log record must never turn into a passing trace prefix."""

import asyncio
import json
import logging
from collections.abc import Callable
from pathlib import Path

import pytest

from spock_trace import CoverageTracker, Recorder, TraceReport, current_recorder


@pytest.fixture
def checker(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.setattr(logging, "raiseExceptions", False)
    # Accept the single valid init and leave evidence of any invocation.
    binary = tmp_path / "spock"
    binary.write_text(
        '#!/bin/sh\ncat > "$0.input"\n'
        """echo '{"version":3,"states":1,"matched":1,"outcome":{"kind":"matches"}}'\n"""
    )
    binary.chmod(0o700)
    return binary


def broken_mapper(record: logging.LogRecord) -> None:
    raise ValueError(record.getMessage())


@pytest.mark.parametrize("verify", [Recorder.check, Recorder.assert_conforms])
@pytest.mark.parametrize("failure", ["duplicate", "mapper"])
def test_capture_failure_blocks_validation(
    checker: Path, verify: Callable[[Recorder], TraceReport], failure: str
) -> None:
    tracker = CoverageTracker()
    rec = Recorder("ledger.spock", spock_bin=checker, partial=True, coverage=tracker)
    log = rec.logger()
    log.info("init", extra={"free": 2})
    if failure == "duplicate":
        log.info("init")
    else:
        rec.logger(mapper=broken_mapper).info("bad reserve")

    assert rec.trace.lines() == ({"state": {"free": 2}},)
    with pytest.raises(RuntimeError, match="log capture failed") as error:
        verify(rec)
    cause = error.value.__cause__
    if failure == "duplicate":
        assert isinstance(cause, RuntimeError) and "init()" in str(cause)
    else:
        assert isinstance(cause, ValueError) and str(cause) == "bad reserve"
    assert not checker.with_suffix(".input").exists()
    assert tracker.traces == 0


def test_first_failure_survives_other_handlers_and_repeated_checks(checker: Path) -> None:
    rec = Recorder("ledger.spock", spock_bin=checker, partial=True)
    rec.logger().info("init")
    rec.logger(mapper=broken_mapper).info("first")
    rec.logger().info("init")
    rec.close()
    for verify in (rec.check, rec.assert_conforms):
        with pytest.raises(RuntimeError, match="log capture failed") as error:
            verify()
        assert str(error.value.__cause__) == "first"
    assert not checker.with_suffix(".input").exists()


@pytest.mark.parametrize("use_async", [False, True])
@pytest.mark.parametrize("body_fails", [False, True])
def test_context_cleans_up_and_preserves_body_error(
    checker: Path, use_async: bool, body_fails: bool
) -> None:
    rec = Recorder("ledger.spock", spock_bin=checker, partial=True)
    attached = logging.Logger("ledger", logging.WARNING)
    previous = current_recorder()

    def body() -> None:
        assert current_recorder() is rec
        rec.attach_logger(attached)
        attached.info("init")
        attached.info("init")
        if body_fails:
            raise LookupError("body failed")

    async def run_async() -> None:
        try:
            async with rec:
                body()
        finally:
            assert current_recorder() is previous

    expected = LookupError if body_fails else RuntimeError
    with pytest.raises(expected, match="body failed" if body_fails else "log capture failed"):
        if use_async:
            asyncio.run(run_async())
        else:
            with rec:
                body()
    assert rec.closed and current_recorder() is previous
    assert attached.level == logging.WARNING and not attached.handlers
    assert not checker.with_suffix(".input").exists()


def test_skipped_record_and_another_recorders_error_allow_a_clean_check(checker: Path) -> None:
    other = Recorder()
    other.logger(mapper=broken_mapper).info("unrelated")
    tracker = CoverageTracker()
    rec = Recorder("ledger.spock", spock_bin=checker, partial=True, coverage=tracker)
    rec.logger().info("init", extra={"free": 2})
    rec.logger(mapper=lambda record: None).info("noise")
    assert rec.assert_conforms().matches
    assert json.loads(checker.with_suffix(".input").read_text()) == {"state": {"free": 2}}
    assert tracker.traces == 1
